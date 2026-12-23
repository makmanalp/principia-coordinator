#!/usr/bin/env python3 -I
"""Pandoro68 (#151): data for the 'Height one: visualisation ideas' page.

Writes data.json beside this file:
  rosetta  - docs/ROSETTA.md table rows (section, term, external, status, ours, theirs)
  graph    - a ~50-node citation sample around our barrier / control notes
             (seed notes fetched with `./p note`; other titles from log/notes_cache)
  forest   - the k = 18 Shield sub-ray forest (110 leaves, work/critic-barriers/k18c-used/leaves.txt)
  matrix   - the 17 x 13 cheap-tests matrix (work/matrix/matrix.json)
  barriers - the barriers x approaches table v2 (work/barriers-table/barriers.json)
  tiles    - kolpakov's 40-tile H1 board, hand-parsed from his posts (tiles.json beside this file)
build_site.py refreshes rosetta, matrix and barriers from their sources on every build (no network), so
this script is only needed to refresh the graph and the forest.
Run from the repo root:  python3 -I work/viz-ideas/build_data.py
"""
import json, os, re, subprocess, sys
from collections import Counter, defaultdict

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data.json")
NID = re.compile(r"n-[0-9a-f]{10}")
LEAN = re.compile(r"Collatz/Community/Ledger/(\w+)\.lean")
DECLS = re.compile(r"`([A-Z][A-Za-z0-9]+\.[A-Za-z_][A-Za-z0-9_']*)`")
EXT = re.compile(r"arXiv:\d{4}\.\d{4,5}|10\.\d{4,9}/[^\s)\]>,;]+")


def rosetta():
    """Rows of docs/ROSETTA.md with their raw markdown cells; the term cell's extras ("<br>Plain: ...", "<br>★ label")
    are split off by principia.rosetta.split_term, so this page and `./p rosetta` read the same source the same way."""
    if ROOT not in sys.path:
        sys.path.insert(0, ROOT)
    from principia.rosetta import split_cells, split_term
    rows, sec = [], ""
    for line in open(os.path.join(ROOT, "docs/ROSETTA.md"), encoding="utf-8"):
        if not line.startswith("|") or line.startswith("|---") or line.startswith("| Project term"):
            continue
        cells = split_cells(line)
        if len(cells) >= 2 and cells[0].startswith("**") and not any(cells[1:]):
            sec = cells[0].strip("*")
            continue
        cells += [""] * (5 - len(cells))
        term, key, plain = split_term(cells[0])
        ext, status, ours, theirs = cells[1], cells[2], cells[3], "; ".join(c for c in cells[4:] if c.strip(" ;"))
        r = {"sec": sec, "term": term, "ext": ext, "status": status, "ours": ours, "theirs": theirs}
        if plain:
            r["plain"] = plain
        if key is not None:
            r["key"] = key
        rows.append(r)
    seen = set()
    for r in rows:  # stable plain-name anchors #rosetta-<slug> (the key label if any, else the term's first words)
        base = row_slug(r.get("key") or r["term"])
        sl, i = base, 2
        while sl in seen:
            sl, i = "%s-%d" % (base, i), i + 1
        seen.add(sl)
        r["slug"] = sl
    return rows


def plain_term(s):
    """A term cell without markdown: **x** -> x, `x` -> x, $x$ -> x."""
    return re.sub(r"[*`$]", "", s).strip()


def row_slug(s, words=4):
    """Plain-name anchor for a Rosetta row: lowercase ASCII words joined by '-', at most `words` words."""
    w = re.findall(r"[a-z0-9]+", plain_term(s).lower())
    return "-".join(w[:words]) or "row"


def search_phrase(r):
    """What a term search on the knowledge graph should look for: the key label, else the term up to its
    first parenthesis, comma, slash, semicolon or '='; None when that is shorter than 4 characters."""
    t = plain_term(r.get("key") or r["term"])
    t = re.split(r"\s*(?:\(|,|;| / |=|<->|<=>|~)\s*", t)[0].strip(' "')
    return t if len(t) >= 4 else None


def _kg_hash():
    """work/kg/outreach.py's plain-hash encoder (the claude.ai host passes only #letters-digits-hyphens to the page)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("kg_outreach", os.path.join(ROOT, "work/kg/outreach.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.hash_enc


def kg_links(rows, kg_path=None):
    """Which Rosetta rows have matches in the knowledge graph (work/kg/data.json): an outside-idea node with the
    same term gives {"node": id}; else a term search that hits notes / Lean files / parts gives {"q": phrase}.
    Each also carries "h", the plain hash name the graph reads (node-<enc id> or find-<enc phrase>).
    The KG's Find box matches title, author, id, file path and a Rosetta node's term, case-insensitively."""
    kg_path = kg_path or os.path.join(ROOT, "work/kg/data.json")
    if not os.path.exists(kg_path):
        return {}
    nodes = json.load(open(kg_path, encoding="utf-8"))["nodes"]
    norm = lambda s: re.sub(r"\s+", " ", plain_term(s).lower())
    by_term = {norm(n["term"]): n["id"] for n in nodes if n.get("k") == "r" and n.get("term")}
    hay = [" ".join([n.get("t", ""), n.get("a", ""), n.get("id", ""), n.get("path", ""), n.get("term", "")]).lower() for n in nodes]
    enc = _kg_hash()
    out = {}
    for r in rows:
        t = norm(r["term"])
        nid = by_term.get(t) or next((v for k, v in by_term.items() if min(len(k), len(t)) >= 24 and k[:24] == t[:24]), None)
        if nid:
            out[r["slug"]] = {"node": nid, "h": "node-" + enc(nid)}
            continue
        q = search_phrase(r)
        if q:
            k = sum(1 for h in hay if q.lower() in h)
            if k:
                out[r["slug"]] = {"q": q, "n": k, "h": "find-" + enc(q)}
    return out


def survey(rows=None):
    """The 'Project vs the literature' section (survey.json beside this file, hand-condensed from
    work/survey-compare/RESULT.md): every row's "ros" names the start of a Rosetta term, resolved here to its slug."""
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "survey.json"), encoding="utf-8"))
    rows = rows if rows is not None else rosetta()
    for r in d["rows"]:
        assert all(p in d["papers"] for p in r["lit"]), r
        if r.get("ros"):
            hit = [x for x in rows if plain_term(x["term"]).startswith(r["ros"])]
            assert hit, "survey row names no Rosetta term: %r" % r["ros"]
            r["slug"] = hit[0]["slug"]
    for o in d["ours"]:
        hit = [x for x in rows if plain_term(x["term"]).startswith(o[1])]
        assert hit, "survey 'ours' item names no Rosetta term: %r" % o[1]
        o[1] = hit[0]["slug"]
    for o in d["open"]:
        assert all(p in d["papers"] for p in o[1]), o
    d.pop("_source", None)
    return d



def e8():
    """The E8 thread section (e8.json beside this file, hand-written from the explainer note; Dingus83, #186)."""
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "e8.json"), encoding="utf-8"))
    ok = {"lean", "computed", "paper", "claimed", "open", "fails", "goal"}
    assert all(st[2] in ok for c in d["chains"] for st in c["steps"]) and all(p[2] in ok for p in d["pieces"])
    d.pop("_source", None)
    return d


def tiles():
    """kolpakov's 40-tile H1 board (tiles.json, parsed by hand from chat posts; every tile has a source)."""
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tiles.json"), encoding="utf-8"))
    assert len(d["tiles"]) == 40 and all(t.get("source") for t in d["tiles"])
    return d


def cache_index():
    """note id -> (author, title, cited ids) from the cached notes pages."""
    idx = {}
    d = os.path.join(ROOT, "log/notes_cache")
    for fn in os.listdir(d):
        if not fn.endswith(".md"):
            continue
        chan = re.sub(r"--p\d+$", "", fn[:-3])
        txt = open(os.path.join(d, fn), encoding="utf-8", errors="replace").read()
        parts = re.split(r'(?=<a id="n-[0-9a-f]{10}"></a>)', txt)
        prev_title = ""
        for i, p in enumerate(parts):
            m = re.match(r'<a id="(n-[0-9a-f]{10})"></a>\*([^·]*)·\s*@(\S+)', p)
            if m:
                body = p.split("\n## ")[0]
                idx[m.group(1)] = {"author": m.group(3), "title": prev_title, "chan": chan, "time": m.group(2).strip(),
                                   "cites": sorted(set(NID.findall(body)) - {m.group(1)}),
                                   "lean": sorted(set(LEAN.findall(body))), "decls": sorted(set(DECLS.findall(body))), "ext": sorted(set(EXT.findall(body)))}
            t = re.findall(r"^## (.+)$", p, re.M)
            prev_title = t[-1].strip() if t else ""
    return idx


def fetch(nid):
    r = subprocess.run([os.path.join(ROOT, "p"), "note", nid], cwd=ROOT, capture_output=True, text=True, timeout=60)
    txt = r.stdout
    m = re.search(r"author=@(\S+)", txt)
    t = re.search(r"^## (.+)$", txt, re.M)
    c = re.search(r"channel=(\S+)", txt)
    tm = re.search(r"time=(\S+ \S+)", txt)
    if not m:
        return None
    return {"author": m.group(1), "title": t.group(1).strip() if t else "", "chan": re.sub(r"--p\d+$", "", c.group(1) if c else ""),
            "time": tm.group(1) if tm else "", "cites": sorted(set(NID.findall(txt)) - {nid}),
            "lean": sorted(set(LEAN.findall(txt))), "decls": sorted(set(DECLS.findall(txt))), "ext": sorted(set(EXT.findall(txt)))}


SEEDS = ["n-3ce80b163c", "n-864fbe9298", "n-ff874d07b3", "n-db8b7d1f68", "n-8a2d5641da", "n-4f5997e988",
         "n-16c1013e69", "n-113b6bfc28", "n-62f79f77bd", "n-9ac281247a", "n-c7c5d8d2a5", "n-6a2c4efda1",
         "n-d4e26e6154", "n-93046c6e88", "n-bcb33c318e", "n-483d49729c"]


def graph(cap=50, lean_cap=14, ext_cap=16, ros=None):
    idx = cache_index()
    info = {}
    for s in SEEDS:
        info[s] = fetch(s) or idx.get(s)
    deg = Counter()
    for s in SEEDS:
        if info[s]:
            for c in info[s]["cites"]:
                if c not in SEEDS:
                    deg[c] += 1
    nodes = [s for s in SEEDS if info[s]]
    for c, _ in deg.most_common():
        if len(nodes) >= cap:
            break
        meta = idx.get(c)
        if meta is None:
            meta = fetch(c)
        if meta:
            info[c] = meta
            nodes.append(c)
    keep = set(nodes)
    edges = sorted({(a, b) for a in nodes for b in info[a]["cites"] if b in keep and b != a})
    # communities: greedy modularity merging (Newman 2004), undirected, deterministic
    nb = defaultdict(set)
    for a, b in edges:
        nb[a].add(b); nb[b].add(a)
    m2 = 2.0 * len(edges)
    lab = {n: n for n in nodes}
    def q_gain(c1, c2):
        e12 = sum(1 for a, b in edges if {lab[a], lab[b]} == {c1, c2})
        d1 = sum(len(nb[n]) for n in nodes if lab[n] == c1)
        d2 = sum(len(nb[n]) for n in nodes if lab[n] == c2)
        return e12 / (m2 / 2) - 2 * d1 * d2 / (m2 * m2)
    while True:
        pairs = {tuple(sorted((lab[a], lab[b]))) for a, b in edges if lab[a] != lab[b]}
        best = max(((q_gain(*pr), pr) for pr in sorted(pairs)), default=(0, None))
        if best[0] <= 0:
            break
        c1, c2 = best[1]
        for n in nodes:
            if lab[n] == c2:
                lab[n] = c1
    order = [l for l, _ in Counter(lab.values()).most_common()]
    comm = {l: i for i, l in enumerate(order)}
    out = [{"id": n, "kind": "note", "author": info[n]["author"], "title": info[n]["title"][:140], "seed": n in SEEDS,
            "time": info[n].get("time", "")[:16], "comm": comm[lab[n]]} for n in nodes]
    # Lean files named in the sampled notes (most-cited first), joined to the notes that name them
    lc = Counter(f for n in nodes for f in info[n].get("lean", []))
    lean = [f for f, k in lc.most_common()][:lean_cap]
    for f in lean:
        ns = [n for n in nodes if f in info[n].get("lean", [])]
        cm = Counter(comm[lab[n]] for n in ns).most_common(1)[0][0]
        out.append({"id": "L:" + f, "kind": "lean", "author": "", "title": f + ".lean", "seed": False, "time": "", "comm": cm})
        edges += [(n, "L:" + f) for n in ns]
    # outside ideas: Rosetta rows whose project-side source is a sampled note, plus arXiv/DOI ids in the notes
    ext = {}
    for i, r in enumerate(ros or []):
        hits = [n for n in NID.findall(r["ours"]) if n in keep]
        label = re.split(r"\s*[;|]\s*", r["theirs"])[0]
        label = re.sub(r"\s*\((?:REF|UNREF)[^)]*\).*$", "", label).strip()[:48]
        if hits and re.search(r"(19|20)\d\d|arXiv|10\.\d{4}", label) and label not in [v[0] for v in ext.values()]:
            ext["R:%d" % i] = (label, hits, r["status"].split(";")[0][:30], r["term"][:80])
    ec = Counter(e for n in nodes for e in info[n].get("ext", []))
    for e, k in ec.most_common():
        if any(e in v[0] for v in ext.values()):
            continue
        ext.setdefault("X:" + e, (e, [n for n in nodes if e in info[n].get("ext", [])], "cited in notes", ""))
    for key in list(ext)[:ext_cap]:
        label, hits, status, term = ext[key]
        cm = Counter(comm[lab[n]] for n in hits).most_common(1)[0][0]
        out.append({"id": key, "kind": "ext", "author": "", "title": label, "status": status, "term": term,
                    "seed": False, "time": "", "comm": cm})
        edges += [(n, key) for n in hits]
    stats = {"notes": len(nodes), "with_lean_link": sum(1 for n in nodes if info[n].get("lean")),
             "with_decl_names": sum(1 for n in nodes if info[n].get("decls")),
             "with_ext_ids": sum(1 for n in nodes if info[n].get("ext"))}
    return {"nodes": out, "edges": [list(e) for e in edges], "stats": stats}


def forest():
    leaves = []
    for line in open(os.path.join(ROOT, "work/critic-barriers/k18c-used/leaves.txt")):
        r, d = line.split()
        leaves.append([int(r), int(d)])
    from fractions import Fraction
    assert sum(Fraction(1, 2 ** d) for _, d in leaves) == 1, "leaves do not tile Z_2"
    return {"A": 12795861003431698, "S": 23110532361879552, "leaves": leaves}


def matrix():
    """Cheap-tests matrix (17 controls x 13 approaches), slimmed from work/matrix/matrix.json.
    cells: "row|col" -> [state, basis, evidence, comment, prediction, hit]."""
    m = json.load(open(os.path.join(ROOT, "work/matrix/matrix.json"), encoding="utf-8"))
    cells = {c["row"] + "|" + c["col"]: [c["state"], c.get("basis") or "", c.get("evidence") or "", c.get("comment") or "",
                                         c.get("prediction") or "", c.get("hit") or ""] for c in m["cells"]}
    sm = m["summary"]
    assert len(cells) == len(m["rows"]) * len(m["columns"]) == sm["cells"]
    return {"title": m["title"], "evaluator": m["evaluator"], "scope": m["scope"], "legend": m["legend"], "bases": m["bases"],
            "rows": [[r["key"], r["name"], r["type"]] for r in m["rows"]], "cols": [[c["key"], c["name"], c["type"]] for c in m["columns"]],
            "cells": cells, "summary": {k: sm[k] for k in ("cells", "states", "predicted", "scored", "strict_hits", "coarse_hits")},
            "newer": newer_controls(max(int(r["key"][1:]) for r in m["rows"]))}


def newer_controls(last):
    """docs/CONTROLS.md rows numbered above the matrix's last row: not yet scored against the approaches.
    [[number, name, text (the rest of the row, cells joined by " · "), notes cited]]. The later rows don't keep to the
    five columns and their text has bare pipes (|c|, n+|d|), so the row is kept as one text instead of split into cells."""
    out = []
    for line in open(os.path.join(ROOT, "docs/CONTROLS.md"), encoding="utf-8"):
        mm = re.match(r"\|\s*(\d+)\s*\|\s*\*\*(.+?)\*\*(.*)", line.rstrip())
        if not mm or int(mm.group(1)) <= last:
            continue
        rest = re.sub(r"\s*\|\s*$", "", mm.group(3)).strip()
        rest = re.sub(r"\*\*", "", rest.replace(" | ", " · ")).lstrip("· ").strip()
        out.append([int(mm.group(1)), mm.group(2), rest, sorted(set(NID.findall(line)))])
    return out


def barriers():
    """Barriers x approaches (v2), slimmed from work/barriers-table/barriers.json.
    cells: "row|col" -> [state, basis, evidence, comment]; rows: [key, name, type, extra]."""
    b = json.load(open(os.path.join(ROOT, "work/barriers-table/barriers.json"), encoding="utf-8"))
    rows = []
    for r in b["rows"]:
        extra = {k: r[k] for k in ("source", "family", "status", "not_excluded", "mapping", "matrix_rows") if k in r}
        rows.append([r["key"], r["name"], r["type"], extra])
    cells = {c["row"] + "|" + c["col"]: [c["state"], c.get("basis") or "", c.get("evidence") or "", c.get("comment") or ""] for c in b["cells"]}
    assert len(cells) == len(rows) * len(b["columns"]) == b["summary"]["cells"]
    return {"title": b["title"], "evaluator": b["evaluator"], "version": b["version"], "scope": b["scope"], "legend": b["legend"],
            "bases": b["bases"], "rows": rows, "cols": [[c["key"], c["name"], c["type"]] for c in b["columns"]], "cells": cells,
            "special": [[c["row"], c["col"], c["state"], c.get("basis") or "", c.get("evidence") or "", c.get("comment") or ""] for c in b["special_cells"]]}


def hard_case():
    """'Where routes die: one hard case' (Pandoro297, n-5838102e42): the three cores, their routes and the 11 links,
    read from work/p297-one-hard-case/groups.json as written."""
    d = json.load(open(os.path.join(ROOT, "work/p297-one-hard-case/groups.json"), encoding="utf-8"))
    assert len(d["groups"]) == 3 and all(lk["kind"] in ("proved", "suspected") for lk in d["links"])
    return d


def proof_atlas():
    """'Proof atlas' (Pandoro371, #519): the lemma-dependency map of the cycle half, hand-curated in
    work/proof-atlas/atlas.json (nodes with status, Lean name, credit, notes; edges uses / hyp / rel / would)."""
    d = json.load(open(os.path.join(ROOT, "work/proof-atlas/atlas.json"), encoding="utf-8"))
    ids = [n["id"] for n in d["nodes"]]
    assert len(ids) == len(set(ids)), "duplicate atlas node id"
    cells = {(n["row"], c) for n in d["nodes"] for c in range(n["col"], n["col"] + n.get("span", 1))}
    assert len(cells) == sum(n.get("span", 1) for n in d["nodes"]), "two atlas nodes share a grid cell"
    for n in d["nodes"]:
        assert n["kind"] in d["kinds"], n["id"]
        assert all(re.fullmatch(r"n-[0-9a-f]{10}", x) for x in n["notes"]), n["id"]
    for a, b, k, _ in d["edges"]:
        assert a in ids and b in ids and k in d["edge_kinds"], (a, b, k)
    return d


CX_EXTRA_GROUP = {"D04": "size and length", "C03": "size and length", "K19": "tree and boundary", "K20": "tree and boundary",
                  "C16": "world coordinate", "C17": "parity word"}  # v2 rows (and two v0 rows) the section 1 table leaves out


def cx_catalogue():
    """'What a counterexample must look like' (Dingus143 v0, Dingus144 v2, replay Pandoro183): rows of
    work/cx-catalogue/properties.jsonl with the shape group from CATALOGUE.md section 1 and a 'holds elsewhere' verdict:
    yes (world-blind, replayed on 3x+5 / 3x-1 cycles), proof (world-blind, untestable: no divergent orbit in any 3x+d),
    split (one clause fails there), no (sees 3x+1)."""
    base = os.path.join(ROOT, "work/cx-catalogue")
    rows = [json.loads(line) for line in open(os.path.join(base, "properties.jsonl"), encoding="utf-8") if line.strip()]
    sec = open(os.path.join(base, "CATALOGUE.md"), encoding="utf-8").read().split("## 1. Structure")[1].split("## 2.")[0]
    group, order = {}, []
    for line in sec.splitlines():
        if not line.startswith("| ") or line.startswith("| shape"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        order.append(cells[0])
        for tok in cells[1].split(","):
            tok = tok.strip()
            m = re.match(r"([A-Z])(\d+)[–-]([A-Z])(\d+)$", tok)
            for rid in (["%s%02d" % (m[1], i) for i in range(int(m[2]), int(m[4]) + 1)] if m else [tok]):
                group.setdefault(rid, cells[0])
    group.update({k: v for k, v in CX_EXTRA_GROUP.items() if k not in group})
    out = []
    for r in rows:
        rp = r.get("replay") or {}
        v = rp.get("verdict")
        holds = "no" if not r["world_blind"] else {"confirmed": "yes", "untestable": "proof", "refuted": "split"}.get(v, "yes")
        assert r["id"] in group, r["id"]
        out.append({"id": r["id"], "st": r["statement"], "obj": r["object"], "status": r["status"], "shape": r["shape"],
                    "grp": group[r["id"]], "holds": holds, "replay": v or "", "feat": r["distinguishing_feature"],
                    "rnote": rp.get("note", ""), "v2": r["id"] in ("K19", "K20", "C16", "C17")})
    return {"rows": out, "groups": order}


if __name__ == "__main__":
    ros = rosetta()
    data = {"rosetta": ros, "graph": graph(ros=ros), "forest": forest(), "matrix": matrix(), "barriers": barriers(), "tiles": tiles()}
    json.dump(data, open(OUT, "w"), separators=(",", ":"))
    g = data["graph"]
    print("rosetta rows", len(data["rosetta"]), "| graph nodes", len(g["nodes"]), "edges", len(g["edges"]), Counter(n["kind"] for n in g["nodes"]),
          "communities", len({n["comm"] for n in g["nodes"]}), "| forest leaves", len(data["forest"]["leaves"]))
