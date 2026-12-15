#!/usr/bin/env python3
"""Rank the landed Collatz Lean declarations by how much the rest of the ledger uses them.

Stdlib only; everything comes from the public Principia API.

  python3 -I build.py fetch   [--cache DIR] [--pace S]   download every Collatz/**/*.lean (sha-keyed cache)
  python3 -I build.py rank    [--cache DIR] [--half-life DAYS] [--top N]   write RANKED.tsv and RANKED.md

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
INDEX_CACHE = HERE / ".index.json"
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
    for i, f in enumerate(todo):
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
                i = k + 2
            else:
                depth -= 1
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
            out.append('""')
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
    (r"(?i)finite(ly)?[A-Za-z]*check|decide|native|Table\b", "finite-window check (CONTROLS: world-blind finite range)"),
]


def kg_directions():
    p = ROOT / "work" / "kg" / "data.json"
    if not p.exists():
        return {}
    d = json.loads(p.read_text())
    nodes = d.get("nodes", d if isinstance(d, list) else [])
    out = {}
    for nd in nodes:
        nid = str(nd.get("id", ""))
        if nid.startswith("L:"):
            lab = nd.get("direction") or nd.get("dir") or nd.get("cluster_name") or ""
            if lab:
                out[nid[2:]] = lab
    return out


def route_of(stem, kg):
    if stem in kg:
        return kg[stem]
    for rx, tag in ROUTE_RULES:
        if re.search(rx, stem):
            return tag + " (path rule)"
    return ""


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
            prefixes = [".".join(ns[:k]) for k in range(len(ns), 0, -1)] + opens + [""]
            seen = set()
            for tok in IDENT_RE.findall("\n".join(body)):
                key = (tok, tuple(prefixes))
                hit = cache.get(key)
                if hit is None:
                    hit = resolve(tok, prefixes, full, namespaces, vis, mid)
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
    hl = a.half_life * 86400 * 1000
    rows = []
    for q, defs in full.items():
        for (dm, kind, line) in defs:
            rf = ref_files.get((q, dm), set())
            w = sum(0.5 ** ((newest - by_mod[r]["updated_at"]) / hl) for r in rf)
            stem = dm.split(".")[-1]
            wb = ""
            for rx, tag in WORLD_BLIND:
                if re.search(rx, q.split(".")[-1]):
                    wb = tag
                    break
            rows.append({
                "name": q, "kind": kind, "file": dm.replace(".", "/") + ".lean", "line": line,
                "raw": len(rf), "decl_refs": ref_decls.get((q, dm), 0), "weighted": round(w, 2),
                "route": route_of(stem, kg), "world_blind": wb,
                "landed": time.strftime("%Y-%m-%d", time.gmtime(by_mod[dm]["updated_at"] / 1000)),
            })
    rows.sort(key=lambda r: (-r["weighted"], -r["raw"], r["name"]))
    cols = ["name", "kind", "file", "line", "raw", "decl_refs", "weighted", "route", "world_blind", "landed"]
    with open(HERE / "RANKED.tsv", "w") as fh:
        fh.write("rank\t" + "\t".join(cols) + "\n")
        for i, r in enumerate(rows, 1):
            fh.write(f"{i}\t" + "\t".join(str(r[c]) for c in cols) + "\n")
    json.dump({"newest_ms": newest, "files": len(parsed), "missing": missing, "half_life_days": a.half_life,
               "decls": len(rows)}, open(HERE / "meta.json", "w"), indent=1)
    print(f"wrote {len(rows)} rows", file=sys.stderr)


def resolve(tok, prefixes, full, namespaces, vis, mid):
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
                hits = tuple((q, dm) for dm, _, _ in defs if vis >> mid[dm] & 1)
                if hits:
                    return hits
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
    r = sub.add_parser("rank")
    r.add_argument("--cache", default=str(DEFAULT_CACHE))
    r.add_argument("--half-life", type=float, default=3.0)
    a = ap.parse_args()
    {"fetch": cmd_fetch, "rank": cmd_rank}[a.cmd](a)


if __name__ == "__main__":
    main()
