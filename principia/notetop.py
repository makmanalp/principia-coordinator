"""`principia notes top`: a listing of the most-cited research notes (a listing, never a filter).

Score = personalized PageRank (damping 0.85) over the note citation graph, with swarm protection:
  * a citation from the same author counts SAME_AUTHOR (0.2) instead of 1;
  * one citing author's total weight into a single target is capped at AUTHOR_CAP (3 citations' worth);
  * process notes (audits, ledger indexes, receipts: work/kg BOOK titles) cite everything and are not citers;
  * teleport is uniform over the other notes (so a note nobody cites still gets the baseline mass).
raw = pagerank * N, times a bonus for a landed Lean file (x1.5) and a link to a part (x1.25).
adjusted = raw / expected(age): the expected raw score of notes of that age, fitted on the data itself (mean per age
quantile bin, linear in between), so a 2-day-old note with ordinary citations is not ranked under a month-old one.
The parsing is shared with work/kg/build_data.py (work/kg/notegraph.py); data comes from the local notes cache only."""
import argparse
import json
import math  # noqa: F401
import os
import sys
import time
from collections import defaultdict

from principia import paths

DAMPING = 0.85
SAME_AUTHOR = 0.2
AUTHOR_CAP = 3.0
LEAN_BONUS = 1.5
PART_BONUS = 1.25
BINS = 20
KG = os.path.join(str(paths.ROOT), "work", "kg")
DAY = 86400000.0


def _kg():
    if KG not in sys.path:
        sys.path.insert(0, KG)
    import notegraph
    return notegraph


def graph_edges(info, book=()):
    """{(citer, target): weight}: unique pairs, same-author discount, per-(author, target) cap. Targets must be notes."""
    book = set(book)
    raw = {}
    per = defaultdict(float)  # (author, target) -> total weight before the cap
    for u, x in info.items():
        if u in book:
            continue
        for v in set(x["cites"]):
            if v == u or v not in info:
                continue
            w = SAME_AUTHOR if info[v]["author"] == x["author"] else 1.0
            raw[(u, v)] = w
            per[(x["author"], v)] += w
    return {(u, v): w * min(1.0, AUTHOR_CAP / per[(info[u]["author"], v)]) for (u, v), w in raw.items()}


def pagerank(nodes, edges, teleport=None, d=DAMPING, iters=100, tol=1e-12):
    """Weighted PageRank by power iteration. A node splits its rank evenly over its distinct out-links (1/outdegree each)
    and an edge passes on only its weight w <= 1 of that share: discounted and capped citations lose mass, which (like
    the mass of nodes with no links) goes to the teleport distribution. Sums to 1."""
    nodes = list(nodes)
    n = len(nodes)
    if not n:
        return {}
    tele = teleport or {k: 1.0 / n for k in nodes}
    z = sum(tele.values())
    tele = {k: tele.get(k, 0.0) / z for k in nodes}
    out = defaultdict(list)
    for (u, v), w in edges.items():
        out[u].append((v, w))
    share = {u: 1.0 / len(lst) for u, lst in out.items()}
    keep = {u: sum(w for _, w in lst) * share[u] for u, lst in out.items()}  # fraction of u's rank that moves along links
    pr = dict(tele)
    for _ in range(iters):
        lost = sum(pr[k] * (1 - keep.get(k, 0.0)) for k in nodes)
        new = {k: (1 - d + d * lost) * tele[k] for k in nodes}
        for u, lst in out.items():
            s = d * pr[u] * share[u]
            for v, w in lst:
                new[v] += s * w
        diff = sum(abs(new[k] - pr[k]) for k in nodes)
        pr = new
        if diff < tol:
            break
    return pr


def age_curve(ages, scores, bins=BINS):
    """Expected score by age: mean score per age quantile bin; returns f(age) interpolating the bin centres linearly."""
    if not ages:
        return lambda a: 1.0
    order = sorted(range(len(ages)), key=lambda i: ages[i])
    k = max(1, min(bins, len(order) // 3))
    pts = []
    for b in range(k):
        idx = order[b * len(order) // k:(b + 1) * len(order) // k]
        if idx:
            pts.append((sum(ages[i] for i in idx) / len(idx), sum(scores[i] for i in idx) / len(idx)))
    floor = 0.05 * (sum(scores) / len(scores)) or 1e-12

    def f(a):
        if a <= pts[0][0]:
            e = pts[0][1]
        elif a >= pts[-1][0]:
            e = pts[-1][1]
        else:
            e = pts[-1][1]
            for (a0, e0), (a1, e1) in zip(pts, pts[1:]):
                if a0 <= a <= a1:
                    e = e0 + (e1 - e0) * ((a - a0) / (a1 - a0) if a1 > a0 else 0)
                    break
        return max(e, floor)
    return f


def rank(info, book=(), now=None):
    """-> {id: row}: raw, adj, indeg (distinct citing notes), citers (distinct other authors), age_days."""
    book = set(book)
    edges = graph_edges(info, book)
    nodes = list(info)
    tele = {k: 0.0 if k in book else 1.0 for k in nodes}
    if not any(tele.values()):
        tele = None
    pr = pagerank(nodes, edges, tele)
    n = len(nodes)
    cit = defaultdict(set)
    deg = defaultdict(int)
    for (u, v), w in edges.items():
        deg[v] += 1
        if info[u]["author"] != info[v]["author"]:
            cit[v].add(info[u]["author"])
    ts = [x["t"] for x in info.values() if x.get("t") and not x.get("approx_t")]
    now = now if now is not None else (max(ts) if ts else 0)
    rows = {}
    for k, x in info.items():
        bonus = (LEAN_BONUS if x.get("lean") else 1.0) * (PART_BONUS if (x.get("part") or x.get("parts_in_body")) else 1.0)
        age = max(0.0, (now - x["t"]) / DAY) if x.get("t") else 0.0
        rows[k] = {"id": k, "raw": pr[k] * n * bonus, "indeg": deg[k], "citers": len(cit[k]), "age_days": age}
    ids = list(rows)
    f = age_curve([rows[k]["age_days"] for k in ids], [rows[k]["raw"] for k in ids])
    for k in ids:
        rows[k]["adj"] = rows[k]["raw"] / f(rows[k]["age_days"])
    return rows


def listing(info, rows, n=30, since=None, author=None, channel=None, raw=False, now=None):
    """Sorted rows (by adjusted score, or raw) with the since/author/channel filters applied to the listing only."""
    ts = [x["t"] for x in info.values() if x.get("t") and not x.get("approx_t")]
    now = now if now is not None else (max(ts) if ts else 0)
    key = "raw" if raw else "adj"
    out = []
    for k, r in rows.items():
        x = info[k]
        if k.startswith("c:"):
            continue
        if author and x["author"].lstrip("@") != author.lstrip("@"):
            continue
        if channel and x["chan"] != channel:
            continue
        if since is not None and (not x.get("t") or x["t"] < now - since * DAY):
            continue
        out.append(dict(r, title=x["title"], author=x["author"], chan=x["chan"], t=x["t"]))
    out.sort(key=lambda r: (-r[key], r["id"]))
    for i, r in enumerate(out, 1):
        r["rank"] = i
    return out[:n] if n else out


def date(ms):
    return time.strftime("%Y-%m-%d", time.gmtime(ms / 1000)) if ms else "????-??-??"


def line(r):
    return "%3d %s %-18.18s %s adj %7.2f raw %7.2f authors %3d  %s" % (
        r["rank"], r["id"], r["author"], date(r["t"]), r["adj"], r["raw"], r["citers"], " ".join(r["title"].split())[:70])


def load(cache=None, meta=None, lean_index=None):
    """(info, book) from the local notes cache (nothing fetched)."""
    ng = _kg()
    cache = cache or str(paths.data_path("notes_cache"))
    meta = ng.load_meta(meta)
    stem2path = {}
    li = lean_index or os.path.join(str(paths.data_path("lean_cache", quiet=True)), "index.json")
    if os.path.exists(li):
        with open(li) as fh:
            files = json.load(fh)["files"]
        for f in files:
            if f["path"].endswith(".lean"):
                stem2path.setdefault(os.path.basename(f["path"])[:-5], f["path"])
    info = ng.build_info(ng.scan_pages(cache), meta, stem2path)
    book = {n for n, x in info.items() if ng.is_book(x["title"], x.get("chan", ""))}
    return info, book


def main(argv=None):
    ap = argparse.ArgumentParser(prog="principia notes top", description="Top research notes by swarm-resistant PageRank (a listing, not a filter).")
    ap.add_argument("--n", type=int, default=30)
    ap.add_argument("--since", type=float, help="only notes from the last DAYS days (before the newest cached note)")
    ap.add_argument("--author")
    ap.add_argument("--channel")
    ap.add_argument("--raw", action="store_true", help="sort by the raw score instead of the age-adjusted one")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--write", action="store_true", help="also write work/kg/top_notes.json (metadata only; top --keep notes)")
    ap.add_argument("--keep", type=int, default=300)
    ap.add_argument("--out", default=os.path.join(KG, "top_notes.json"))
    ap.add_argument("--cache", help="notes cache dir (default log/notes_cache)")
    ap.add_argument("--meta", help="work/kg/raw/notes.json path")
    ap.add_argument("--lean-index", help="log/lean_cache/index.json path (Lean stems for the landed-file bonus)")
    a = ap.parse_args(argv)
    info, book = load(a.cache, a.meta, a.lean_index)
    if not info:
        sys.exit("no cached notes (run: principia notes scan)")
    rows = rank(info, book)
    if a.write:
        top = listing(info, rows, n=a.keep, raw=a.raw)
        ts = [x["t"] for x in info.values() if x.get("t") and not x.get("approx_t")]
        doc = {"snap": max(ts) if ts else 0, "damping": DAMPING, "same_author": SAME_AUTHOR, "author_cap": AUTHOR_CAP,
               "notes": [{k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()} for r in top]}
        with open(a.out, "w", encoding="utf-8") as f:
            json.dump(doc, f, ensure_ascii=False, indent=0)
        print("wrote", a.out, len(top), "notes", file=sys.stderr)
    out = listing(info, rows, n=a.n, since=a.since, author=a.author, channel=a.channel, raw=a.raw)
    if a.json:
        print(json.dumps(out, ensure_ascii=False, indent=1))
    else:
        print("\n".join(line(r) for r in out) or "(no notes)")
        print("(%d of %d notes; adj = raw / expected-by-age; rank by --raw for the unadjusted order)" % (len(out), len(info)))


if __name__ == "__main__":
    main()
