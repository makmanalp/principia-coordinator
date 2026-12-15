#!/usr/bin/env python3
"""Rank the landed Collatz Lean declarations by how much the rest of the ledger uses them.

Stdlib only; everything comes from the public Principia API.

  python3 -I build.py fetch   [--cache DIR] [--pace S]   download every Collatz/**/*.lean (sha-keyed cache)
  python3 -I build.py rank    [--cache DIR] [--half-life DAYS] [--top N] [--min-fam N] [--tsv-min N]
                                                      write RANKED.md (top theorems + vocabulary) and RANKED.tsv

Method (rank):
  1. Parse every file: strip comments, track `namespace`/`section`/`end` and `open`, read declarations
     (theorem/lemma/def/abbrev/structure/class/inductive/instance/opaque) with their qualified names.
  2. Imports give each file its transitive import closure (Collatz modules only).
  3. Every identifier token in a declaration's text is resolved against declarations that the file can see
     (its import closure), using Lean's lookup order: current namespace and its parents, then `open`s,
     then the root. A dotted token whose head is not a namespace (generalized field notation, `h.foo`)
     falls back to its tail. Only project declarations are resolved; Mathlib names are ignored.
  4. For each declaration: raw = number of OTHER files that reference it; decl_refs = number of declarations in
     other files that reference it; weighted = sum over referencing files of 0.5 ** (age_days / half_life),
     age measured from the newest file in the index (file `updated_at`, the landing time for landed files).
  5. Route tag: the knowledge-graph direction of the defining file (work/kg/data.json, node L:<stem>) when it
     has one, else a keyword rule on the file path (see ROUTE_RULES). World-blind flag: see WORLD_BLIND.
"""
import argparse
import gzip
import json
import math
import os
import re
import sys
import time
import urllib.request
from collections import defaultdict
from pathlib import Path
from urllib.parse import quote

BASE = "https://principia-math.com/api/collatz"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DEFAULT_CACHE = ROOT / "log" / "lean_cache" / "files"   # same sha-keyed layout as `./p lean get`
INDEX_CACHE = ROOT / "log" / "lean_cache" / "useful_theorems_index.json"  # 3.8 MB, kept out of the repo
UA = "principia-useful-theorems/0.1"


def get(url, accept="application/json"):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": accept, "Accept-Encoding": "gzip"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                raw = r.read()
                if r.headers.get("Content-Encoding") == "gzip":
                    raw = gzip.decompress(raw)
                return raw
        except Exception as e:  # noqa: BLE001 - retry anything transient
            if attempt == 3:
                raise
            time.sleep(2 + 4 * attempt)


def load_index(refresh=False):
    if refresh or not INDEX_CACHE.exists() or time.time() - INDEX_CACHE.stat().st_mtime > 3600:
        INDEX_CACHE.write_bytes(get(f"{BASE}/files"))
    d = json.loads(INDEX_CACHE.read_text())
    return [f for f in d["files"] if f["path"].startswith("Collatz/") and f["path"].endswith(".lean")]


def local(cache, f):
    return Path(cache) / f"{f['sha']}.lean"


def cmd_fetch(a):
    files = load_index(refresh=True)
    todo = [f for f in files if not local(a.cache, f).exists()]
    print(f"{len(files)} Collatz files, {len(todo)} to fetch", flush=True)
    Path(a.cache).mkdir(parents=True, exist_ok=True)
    if a.reverse:
        todo.reverse()
    for i, f in enumerate(todo):
        if local(a.cache, f).exists():  # a second fetcher may have got it
            continue
        try:
            raw = get(f"{BASE}/file?path={quote(f['path'], safe='/')}&raw=1", "text/plain")
        except Exception as e:  # noqa: BLE001
            print(f"FAIL {f['path']}: {e}", flush=True)
            continue
        lp = local(a.cache, f)
        tmp = lp.with_name(lp.name + f".{os.getpid()}.tmp")
        tmp.write_bytes(raw)
        os.replace(tmp, lp)
        if i % 500 == 0:
            print(f"{i}/{len(todo)}", flush=True)
        time.sleep(a.pace)
    print("done", flush=True)


# ------------------------------------------------------------------ parsing
DECL_KW = r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)"
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class inductive|class|inductive|instance|opaque|axiom)"
    r"(?:\s*\([^)]*\))?\s+([^\s:({\[]+)"
)
NS_RE = re.compile(r"^namespace\s+(\S+)")
SEC_RE = re.compile(r"^(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$")
END_RE = re.compile(r"^end(?:\s+(\S+))?\s*$")
OPEN_RE = re.compile(r"^open\s+(?:scoped\s+)?([A-Za-z0-9_.' ]+?)(?:\s+in)?\s*(?:hiding.*|renaming.*|\(.*)?$")
IMPORT_RE = re.compile(r"^import\s+(.+)$")
IDENT_RE = re.compile(r"(?<![A-Za-z0-9_'.])[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?À-ɏͰ-Ͽ₀-ₜ]*"
                      r"(?:\.[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?À-ɏͰ-Ͽ₀-ₜ]*)*")


def strip_comments(text):
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth:
            j = text.find("-/", i)
            k = text.find("/-", i)
            if j < 0:
                break
            if 0 <= k < j:
                depth += 1
                out.append("\n" * text.count("\n", i, k))
                i = k + 2
            else:
                depth -= 1
                out.append("\n" * text.count("\n", i, j))
                i = j + 2
            continue
        k = text.find("/-", i)
        l = text.find("--", i)
        q = text.find('"', i)
        cands = [x for x in (k, l, q) if x >= 0]
        if not cands:
            out.append(text[i:])
            break
        m = min(cands)
        out.append(text[i:m])
        if m == q:  # string literal: skip to its end
            e = m + 1
            while e < n and text[e] != '"':
                e += 2 if text[e] == "\\" else 1
            out.append('""' + "\n" * text.count("\n", m, e))
            i = e + 1
        elif m == k:
            depth = 1
            i = k + 2
        else:
            e = text.find("\n", l)
            i = n if e < 0 else e
    return "".join(out)


def parse(text):
    """-> imports, decls [(qualname, kind, line, body_tokens(list), ns_stack, opens)]"""
    text = strip_comments(text)
    imports, decls = [], []
    scopes = []          # list of (kind, name, opens_len)
    opens = []
    cur = None
    for ln_no, line in enumerate(text.split("\n"), 1):
        if not line or line[0].isspace():
            if cur is not None:
                cur[3].append(line)
            continue
        s = line.rstrip()
        m = IMPORT_RE.match(s)
        if m:
            imports += m.group(1).split()
            continue
        m = NS_RE.match(s)
        if m:
            scopes.append(("ns", m.group(1), len(opens)))
            cur = None
            continue
        m = SEC_RE.match(s)
        if m:
            scopes.append(("sec", m.group(1) or "", len(opens)))
            cur = None
            continue
        m = END_RE.match(s)
        if m:
            if scopes:
                _, _, ol = scopes.pop()
                del opens[ol:]
            cur = None
            continue
        m = OPEN_RE.match(s)
        if m and not s.rstrip().endswith(" in"):
            opens += m.group(1).split()
            cur = None
            continue
        m = DECL_RE.match(s)
        if m:
            kind, name = m.group(1), m.group(2)
            if re.search(r"\bprivate\b", s[:m.start(1)]):
                kind = "private " + kind
            ns = ".".join(x[1] for x in scopes if x[0] == "ns")
            if name.startswith("_root_."):
                q = name[7:]
            else:
                q = f"{ns}.{name}" if ns else name
            if kind == "instance" and (name.startswith(":") or name == "("):
                q = None
            cur = [q, kind, ln_no, [s[m.end():]], [x[1] for x in scopes if x[0] == "ns"], list(opens)]
            decls.append(cur)
            continue
        if cur is not None:
            cur[3].append(line)
    return imports, decls


# ------------------------------------------------------------------ routes / world-blind
ROUTE_RULES = [  # (regex on file stem, route tag); first match wins; used only when the KG has no direction
    (r"Checker|Certificate|Cert\b|Sound|Verif|Table|Forest|Leaf|Tree", "certificates/checkers"),
    (r"Cycle", "no-cycles"),
    (r"Affine|Ray|Line|Adic|Residue|Mod\d|Congru", "2-adic/3-adic affine"),
    (r"Shortcut|Basic|Syracuse|Accel|Odd", "basics (map/shortcut)"),
    (r"Rank|Potential|Drift|Descent|Lyapunov|Height", "descent/potential"),
    (r"Density|Measure|Almost|Tao|Krasikov|Terras|Stopping", "density/almost-all"),
    (r"Reduction|OpenStep|Route", "reduction chain"),
    (r"Tripling|Funded|Retim|Fold|Clock|Shell", "tripling/funded-expansion"),
    (r"MDP|Mdp|Game|Strategy", "MDP/game"),
]
# CONTROLS.md world-blind rows, applied only where the class is unambiguous from the declaration name/file:
WORLD_BLIND = [
    (r"(?i)almost_?all|almostEvery|density|densit[yi]|logDens|naturalDens", "density (CONTROLS 8, 17)"),
    (r"(?i)classSize|class_size|inverseTree|predecessorCount", "class size (CONTROLS 29)"),
]


def kg_directions():
    """stem -> KG cluster name (the graph's 'direction' grouping) for the Lean files the graph holds."""
    p = ROOT / "work" / "kg" / "data.json"
    if not p.exists():
        return {}
    d = json.loads(p.read_text())
    names = [c.get("name", "") for c in d.get("clusters", [])]
    out = {}
    for nd in d.get("nodes", []):
        nid = str(nd.get("id", ""))
        c = nd.get("c")
        if nid.startswith("L:") and isinstance(c, int) and 0 <= c < len(names):
            out[nid[2:]] = names[c]
    return out


def route_of(stem, users, kg):
    if stem in kg:
        return kg[stem]
    votes = defaultdict(int)
    for u in users:
        if u in kg:
            votes[kg[u]] += 1
    if votes:
        return max(votes, key=lambda k: (votes[k], k)) + " (via users)"
    for rx, tag in ROUTE_RULES:
        if re.search(rx, stem):
            return tag + " (path rule)"
    return ""


USE_WHEN_NOTE = "n-bdb2f687d1"   # @uimspeedrun's survey: section 2.1 "use when ... -> exact Lean name"


def use_when_index():
    """short or dotted name -> 'use when' text, parsed from the survey note's index tables."""
    try:
        d = json.loads(get(f"{BASE}/note?id={USE_WHEN_NOTE}"))
    except Exception as e:  # noqa: BLE001
        print(f"use-when note not fetched: {e}", file=sys.stderr)
        return {}
    note = d.get("note", d)
    body = note.get("body") or note.get("content") or note.get("text") or ""
    out = {}
    for line in body.split("\n"):
        if not line.startswith("| ") or "use when" in line or line.startswith("| ---"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 2:
            continue
        for nm in re.findall(r"`([^`]+)`", cells[1]):
            nm = nm.split()[0]
            if re.fullmatch(r"[A-Za-z_][\w'.]*", nm):
                out.setdefault(nm, cells[0])
    return out


def our_use_when():
    p = HERE / "use_when_ours.tsv"
    out = {}
    if p.exists():
        for line in p.read_text().splitlines():
            if line and not line.startswith("#") and "\t" in line:
                k, v = line.split("\t", 1)
                out[k] = v
    return out


def family(mod):
    """File family: a shard directory (Ledger/PowerDepth13Cases/PA000 -> PowerDepth13Cases/) counts as one family;
    otherwise the leading CamelCase word plus digits of the file name (as in n-dc786ccb85)."""
    rest = re.sub(r"^Collatz\.(Community\.)?(Ledger\.|Routes\.)?", "", mod).split(".")
    if len(rest) > 1:
        return rest[0] + "/"
    m = re.match(r"[A-Z]+[a-z]*\d*", rest[0])
    return m.group(0) if m else rest[0]


# ------------------------------------------------------------------ rank
def cmd_rank(a):
    files = load_index()
    by_mod = {}
    for f in files:
        by_mod[f["path"][:-5].replace("/", ".")] = f
    mods = sorted(by_mod)
    mid = {m: i for i, m in enumerate(mods)}
    parsed = {}
    missing = 0
    t0 = time.time()
    for m in mods:
        lp = local(a.cache, by_mod[m])
        if not lp.exists():
            missing += 1
            continue
        parsed[m] = parse(lp.read_text(errors="replace"))
    print(f"parsed {len(parsed)} files ({missing} not cached) in {time.time()-t0:.0f}s", file=sys.stderr)

    # transitive import closure as bitmasks
    direct = {m: [mid[i] for i in parsed[m][0] if i in mid] for m in parsed}
    closure = {}
    for m in mods:
        if m in closure or m not in parsed:
            continue
        stack = [(m, iter(direct[m]))]
        while stack:
            cm, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                mask = 0
                for j in direct[cm]:
                    mask |= (1 << j) | closure.get(mods[j], 0)
                closure[cm] = mask
                continue
            nm = mods[nxt]
            if nm not in closure and nm in parsed and all(nm != s[0] for s in stack):
                stack.append((nm, iter(direct[nm])))

    # declaration table
    full = {}                           # qualname -> list of (module, kind, line)
    namespaces = set()
    for m, (_, decls) in parsed.items():
        for q, kind, line, *_ in decls:
            if not q:
                continue
            full.setdefault(q, []).append((m, kind, line))
            parts = q.split(".")
            for k in range(1, len(parts)):
                namespaces.add(".".join(parts[:k]))
    print(f"{sum(len(v) for v in full.values())} declarations, {len(full)} names", file=sys.stderr)

    ref_files = defaultdict(set)        # (qualname, module) -> referencing modules
    ref_decls = defaultdict(int)
    newest = max(f["updated_at"] for f in files)
    t0 = time.time()
    for m, (_, decls) in parsed.items():
        vis = closure.get(m, 0) | (1 << mid[m])
        cache = {}
        for q, kind, line, body, ns, opens in decls:
            comps = [c for x in ns for c in x.split(".")]
            nsp = [".".join(comps[:k]) for k in range(len(comps), 0, -1)]
            # `open X` inside namespace N also opens N.X (and N's parents' X)
            opn = [f"{p}.{o}" for o in opens for p in nsp] + opens
            prefixes = nsp + opn + [""]
            seen = set()
            for tok in IDENT_RE.findall("\n".join(body)):
                key = (tok, tuple(prefixes))
                hit = cache.get(key)
                if hit is None:
                    hit = resolve(tok, prefixes, full, namespaces, vis, mid, m)
                    cache[key] = hit
                for h in hit:
                    if h[1] != m:
                        seen.add(h)
            for h in seen:
                if h[0] == q:
                    continue
                ref_decls[h] += 1
                ref_files[h].add(m)
    print(f"resolved in {time.time()-t0:.0f}s", file=sys.stderr)

    kg = kg_directions()
    uw, ours = use_when_index(), our_use_when()
    hl = a.half_life * 86400 * 1000
    wt = {m: 0.5 ** ((newest - by_mod[m]["updated_at"]) / hl) for m in parsed}
    rows = []
    for q, defs in full.items():
        for (dm, kind, line) in defs:
            rf = ref_files.get((q, dm), set())
            fam = defaultdict(float)
            for r in rf:
                fk = family(r)
                fam[fk] = max(fam[fk], wt[r])
            stem = dm.split(".")[-1]
            short = q.split(".")[-1]
            wb = ""
            for rx, tag in WORLD_BLIND:
                if re.search(rx, short):
                    wb = tag
                    break
            hint, src = "", ""
            for key in (q, ".".join(q.split(".")[-2:]), short):
                if key in uw:
                    hint, src = uw[key], "uimspeedrun"
                    break
                if key in ours:
                    hint, src = ours[key], "ours"
                    break
            rows.append({
                "name": q, "kind": kind, "file": dm.replace(".", "/") + ".lean", "line": line,
                "raw": len(rf), "families": len(fam), "decl_refs": ref_decls.get((q, dm), 0),
                "weighted": round(sum(wt[r] for r in rf), 2), "weighted_fam": round(sum(fam.values()), 2),
                "route": route_of(stem, [r.split(".")[-1] for r in rf], kg) if rf else "",
                "world_blind": wb, "use_when": hint, "use_when_src": src,
                "landed": time.strftime("%Y-%m-%d", time.gmtime(by_mod[dm]["updated_at"] / 1000)),
            })
    rows.sort(key=lambda r: (r["families"] < a.min_fam, -r["weighted_fam"], -r["families"], -r["raw"], r["name"]))
    cols = ["name", "kind", "file", "line", "raw", "families", "decl_refs", "weighted", "weighted_fam",
            "route", "world_blind", "use_when_src", "use_when", "landed"]
    with open(HERE / "RANKED.tsv", "w") as fh:
        fh.write("rank\t" + "\t".join(cols) + "\n")
        for i, r in enumerate(rows, 1):
            if r["raw"] >= a.tsv_min:  # rank stays the overall rank
                fh.write(f"{i}\t" + "\t".join(str(r[c]).replace("\t", " ") for c in cols) + "\n")
    meta = {"newest": time.strftime("%Y-%m-%d %H:%M UTC", time.gmtime(newest / 1000)), "files": len(parsed),
            "missing": missing, "half_life_days": a.half_life, "decls": len(rows),
            "referenced": sum(1 for r in rows if r["raw"])}
    json.dump(meta, open(HERE / "meta.json", "w"), indent=1)
    write_md(rows, meta, a.top, a.min_fam)
    print(f"wrote {len(rows)} rows", file=sys.stderr)


def write_md(rows, meta, top, min_fam):
    by_raw = sorted(rows, key=lambda r: (-r["families"], -r["raw"], r["name"]))
    rank_raw = {id(r): i for i, r in enumerate(by_raw, 1)}
    L = []
    L.append("# Useful theorems: the landed Collatz Lean ledger ranked by live use\n")
    L.append(f"Snapshot: {meta['files']} landed `Collatz/**/*.lean` files, {meta['decls']} declarations "
             f"({meta['referenced']} used by at least one other file); newest landing {meta['newest']}. "
             f"Built by `build.py` (stdlib, public API) for backlog #211.\n")
    L.append("Companion to @uimspeedrun's ledger survey (n-bdb2f687d1, ranking appendix n-dc786ccb85), whose "
             "\"use when … → exact Lean name\" index is the place to look things up. This list adds a "
             "**recency** signal: a reference counts 0.5^(age/{:g} days), so results that live routes keep "
             "importing rise and abandoned routes sink.\n".format(meta["half_life_days"]))
    L.append("Columns: **files** = other landed files that use the declaration; **fam** = distinct file "
             "families among them (leading CamelCase word plus digits, as in n-dc786ccb85, and a shard "
             "directory such as `PowerDepth13Cases/` counts as one family, so a generated page series counts once); **decls** = declarations in other files that use it; **w** = "
             "recency-weighted files; **w·fam** = recency-weighted families (each family weighted by its newest "
             "user), the sort key, over declarations used by at least "+str(min_fam)+" families; **raw#** = rank by fam alone. Route = knowledge-graph direction of the "
             "defining file (work/kg), or the majority direction of its users (\"via users\"), else a path rule. "
             "*Use when*: (u) from uimspeedrun's index, (ours) written here.\n")
    L.append("## Theorems and lemmas agents reach for now (top {})\n".format(top))
    L.append("| # | raw# | Lean name | file | files | fam | decls | w | w·fam | route | world-blind | use when |")
    L.append("| ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |")
    thm = [r for r in rows if r["kind"] in ("theorem", "lemma")]
    raw_t = {id(r): i for i, r in enumerate(sorted(thm, key=lambda r: (-r["families"], -r["raw"], r["name"])), 1)}
    rank_raw.update(raw_t)
    for i, r in enumerate(thm[:top], 1):
        f = r["file"].replace("Collatz/Community/Ledger/", "CL/").replace("Collatz/Ledger/", "L/")
        uw = r["use_when"]
        if uw:
            uw = uw + (" (u)" if r["use_when_src"] == "uimspeedrun" else " (ours)")
        L.append(f"| {i} | {rank_raw[id(r)]} | `{r['name']}` | `{f}` | {r['raw']} | {r['families']} | "
                 f"{r['decl_refs']} | {r['weighted']} | {r['weighted_fam']} | {r['route']} | {r['world_blind']} | "
                 f"{uw.replace('|', '/')} |")
    L.append("\n## Vocabulary: the definitions most used now\n")
    L.append("Definitions, structures and abbreviations ranked the same way (raw# among definitions). These are "
             "the objects the live routes state things about; the theorems above are mostly about them.\n")
    L.append("| # | raw# | Lean name | kind | file | files | fam | w·fam | route | use when |")
    L.append("| ---: | ---: | --- | --- | --- | ---: | ---: | ---: | --- | --- |")
    dfn = [r for r in rows if r["kind"] not in ("theorem", "lemma") and not r["kind"].startswith("private")]
    raw_d = {id(r): i for i, r in enumerate(sorted(dfn, key=lambda r: (-r["families"], -r["raw"], r["name"])), 1)}
    for i, r in enumerate(dfn[:25], 1):
        f = r["file"].replace("Collatz/Community/Ledger/", "CL/").replace("Collatz/Ledger/", "L/")
        uw = r["use_when"]
        if uw:
            uw = uw + (" (u)" if r["use_when_src"] == "uimspeedrun" else " (ours)")
        L.append(f"| {i} | {raw_d[id(r)]} | `{r['name']}` | {r['kind']} | `{f}` | {r['raw']} | {r['families']} | "
                 f"{r['weighted_fam']} | {r['route']} | {uw.replace('|', '/')} |")
    L.append("\n`CL/` = `Collatz/Community/Ledger/`, `L/` = `Collatz/Ledger/`. Names are fully qualified. "
             "Full list (all kinds, overall rank): RANKED.tsv.\n")
    (HERE / "RANKED.md").write_text("\n".join(L) + "\n" + CAVEATS)


CAVEATS = """## Notes on the 15 Dec snapshot

- Cross-check against n-dc786ccb85 (files / families): `shortcutIterate_add_pow` 1153 / 161 here vs 1155 / 159
  there, `reachesOne_iff_shortcut` 316 / 57 vs 319 / 55, `shortcutSlope_eq_three_pow` 256 / 69 vs 245 / 65. The two
  methods agree where they overlap; this one also follows `open`s and nested namespaces and reads the large files.
- uimspeedrun's new generic modules (`ShortcutBasics`, `CheckerCore`/`CheckerSound`, `AffineCertificates`,
  `RankCriterion`, `CheckerRequests`) landed on 15 Dec and have almost no users yet, so they cannot rank here.
  Rerunning in a few days shows whether new work picks them up; weighting by recency is meant to make that visible.
- No declaration in the two tables above carries a world-blind flag; the 9 flagged ones (density statements) are in
  RANKED.tsv.

## Method and caveats

- References are resolved per declaration with Lean's lookup order (namespace and parents, `open`s, root) against
  the declarations visible through the referencing file's transitive imports; generalized field notation (`h.foo`)
  falls back to the tail name. Text-level: no elaboration, so names produced by `simp` sets, instances found by
  typeclass search, notation and macros are missed, and a local variable that shadows a ledger name is
  over-counted.
- Self-references and the defining file are excluded; a file counts once however often it mentions the name.
- `updated_at` from the public file index is used as the landing time; a file re-uploaded later looks younger.
- Route tags are only as good as the knowledge graph's clusters, which cover a few hundred of the ~12.9k files; tags
  marked "via users" or "path rule" are weaker.
- World-blind flags are set only by declaration name for classes that docs/CONTROLS.md rows 8, 17 and 29 call
  world-blind (density / almost-all statements, class-size lower bounds); blank means not assessed, not "safe".
- RANKED.tsv keeps every declaration used by at least 2 other files (`--tsv-min`); its rank column is the
  overall rank (declarations used by at least 3 families first, then by w·fam).
- Regenerate: `python3 -I build.py fetch && python3 -I build.py rank` (fetch caches by sha; `--half-life` to retune).
"""


def resolve(tok, prefixes, full, namespaces, vis, mid, here):
    """Project declarations a token can mean, restricted to visible modules. Returns tuple of (qualname, module)."""
    cands = [tok]
    parts = tok.split(".")
    # generalized field notation: `h.foo.bar` where h is local -> try tails
    for k in range(1, len(parts)):
        cands.append(".".join(parts[k:]))
    for c in cands:
        for p in prefixes:
            q = f"{p}.{c}" if p else c
            defs = full.get(q)
            if defs:
                hits = tuple((q, dm) for dm, kind, _ in defs
                             if vis >> mid[dm] & 1 and (dm == here or not kind.startswith("private")))
                if hits:
                    own = tuple(h for h in hits if h[1] == here)
                    return own or hits
        # a resolvable namespace head means the tail is a projection, not a local variable: stop here
        if c.split(".")[0] in namespaces and c is tok:
            continue
    return ()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fetch")
    f.add_argument("--cache", default=str(DEFAULT_CACHE))
    f.add_argument("--pace", type=float, default=0.05)
    f.add_argument("--reverse", action="store_true", help="walk the list backwards (run a second fetcher)")
    r = sub.add_parser("rank")
    r.add_argument("--cache", default=str(DEFAULT_CACHE))
    r.add_argument("--half-life", type=float, default=3.0)
    r.add_argument("--top", type=int, default=50)
    r.add_argument("--tsv-min", type=int, default=2, help="RANKED.tsv keeps declarations used by this many other files")
    r.add_argument("--min-fam", type=int, default=3, help="RANKED.md lists only declarations used by this many families")
    a = ap.parse_args()
    {"fetch": cmd_fetch, "rank": cmd_rank}[a.cmd](a)


if __name__ == "__main__":
    main()
