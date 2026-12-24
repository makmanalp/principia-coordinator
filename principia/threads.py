"""`./p threads`: fruitful lines of work in the knowledge graph (backlog #254).

A thread is a chain (in practice a small DAG) of notes, parts and Lean landings that built on each other toward one
result, e.g. a criterion note -> its Lean landing -> a sharp threshold -> a proof -> reviews -> a ledger -> a no-go.

Inputs are local only (nothing is fetched): the notes cache parsed by work/kg/notegraph.py (via notetop.load), the KG's
part snapshot work/kg/raw/parts.json and the Lean file index log/lean_cache/index.json.

Graph: notes, Lean files (L:<stem>) and parts (P:<id>). Edges: note -> note citations; "Landed X" receipts and short
notes naming a file -> L:X; parts -> the notes their goal names and the notes naming the part, part -> its lean_file,
part -> the part whose thread it was spawned from. Inventory notes (ledger indexes, notes citing more than MAX_OUT
notes or naming more than MAX_LEAN files) are left out, and so are hubs' triangles.

Detection: every edge gets a weight from its kind, its triangle support (common neighbours that are not hubs: two
notes that cite each other's sources or are cited together built on each other) and the time gap; then Louvain
(modularity, deterministic seed), with communities larger than MAX_SIZE split again on their own subgraph, then
neighbouring communities joined back when the weight between them is large (Louvain cuts long chains). A community
is a thread when it has at least MIN_NODES nodes and at least 2 authors or 1 Lean landing.

Labels: goal = title of the most-cited note inside the thread; contributors with counts; Lean landings; spine (the
longest citation chain inside); roots (outside notes and receipts it started from: a note sits in one thread, so a
seed shared by several lines shows as a root of each); open link = an open part, else the newest note nothing in
the thread builds on; status open / no-go / landed; time span. Score favours cross-author citations, landings,
outside citations and several real contributors (one-author slice series sink).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import random
import re
import sys
import time
import urllib.parse
from collections import Counter, defaultdict
from collections.abc import Iterable, Mapping
from typing import Any

from principia import paths

MAX_OUT = 25  # a note citing more notes than this is an inventory, not a step
MAX_LEAN = 6  # a note naming more Lean files than this is an inventory
LEAN_MENTION_MAX = (
    4  # note -> file mention edges only from notes naming at most this many files
)
LEAN_HUB = 40  # a file named by more notes than this is a hub (CollatzConjecture...): no mention edges
HUB_DEG = 60  # neighbours with a higher degree do not count as triangle support
MAX_SIZE = 30  # communities above this are split again
MIN_NODES = 4
MERGE_ALPHA = 0.5  # join neighbouring communities whose cut is at least this share of the smaller one's weight
MERGE_MAX = 60
LEAN_CAP = 8  # Lean files past this add nothing to the score (slice series land dozens)
ROOTS = 8  # outside notes listed as where a thread started
OLD_GAP_DAYS = (
    21.0  # a citation of a note this much older counts half (foundations, not steps)
)
DAY = 86400000.0
RES = 0.5
SEED = 7

W_CITE = 1.0
W_LAND = 2.0  # receipt note <-> its file
W_LEAN = 1.0  # note names a file
W_PART = 1.5  # part <-> note
W_PARTLEAN = 2.0  # part <-> its lean file
W_THREAD = 1.5  # part <-> the part it was spawned from

NID = re.compile(r"n-[0-9a-f]{10}")
LANDED = re.compile(r"^\s*(?:Landed|Landing)\b|\blanded\b", re.I)
INVENTORY = re.compile(
    r"ledger index|catch-up batch|batch \d+ index|duplicate check|newly landed|^\s*prior-art check|^\s*progress review",
    re.I,
)
NOGO = re.compile(
    r"no-go|\bno go\b|obstruction|\bbarrier\b|impossib|cannot|can't|does not (?:hold|close|extend|survive|work)|"
    r"\bfails?\b|\bdead\b|counterexample|refut|no argument|not proved|does not",
    re.I,
)
OPEN_STATUS = ("open", "held")

Info = Mapping[str, Mapping[str, Any]]
Part = Mapping[str, Any]


def _thread_of(href: str) -> str:
    q = urllib.parse.urlparse(href or "").query
    return urllib.parse.parse_qs(q).get("thread", [""])[0]


def is_inventory(x: Mapping[str, Any]) -> bool:
    return (
        len(x.get("cites", ())) > MAX_OUT
        or len(x.get("lean", ())) > MAX_LEAN
        or bool(INVENTORY.search(x.get("title", "")))
    )


PROCESS = re.compile(
    r"^\s*(?:\[auditor[^\]]*\]|historian|note verification|audit piece|piece \d+ audit|check the claims:|"
    r"find the missing step:|formalize a claim:|outside news|literature map|audit\b|adversarial audit|crash-test)|"
    r"\baudit(?:ed)? (?:of )?(?:piece|batch)|pieces? \d+",
    re.I,
)


def is_process(x: Mapping[str, Any]) -> bool:
    """Bookkeeping or a part seed: never a thread's goal or open link while a real note is there."""
    title = x.get("title", "")
    return bool(
        PROCESS.search(title) or INVENTORY.search(title) or LANDED.search(title)
    )


def landed_stems(x: Mapping[str, Any]) -> list[str]:
    """Files a receipt note lands: the stems in its title, else all of them when it names at most two."""
    title = x.get("title", "")
    if not LANDED.search(title):
        return []
    lean = list(x.get("lean", ()))
    named = [s for s in lean if s in title]
    return named or (lean if len(lean) <= 2 else [])


class Graph:
    """Undirected weighted graph plus the directed citation edges (for successors and in-degrees)."""

    def __init__(self) -> None:
        self.w: dict[tuple[str, str], float] = defaultdict(float)
        self.kind: dict[tuple[str, str], str] = {}
        self.cites: dict[str, set[str]] = defaultdict(
            set
        )  # u -> notes u cites (directed)
        self.adj: dict[str, set[str]] = defaultdict(set)

    def add(self, a: str, b: str, w: float, kind: str) -> None:
        if a == b:
            return
        k = (a, b) if a < b else (b, a)
        if w > self.w.get(k, 0.0):
            self.w[k] = w
            self.kind[k] = kind
        self.adj[a].add(b)
        self.adj[b].add(a)

    def nodes(self) -> set[str]:
        return set(self.adj)


def build_graph(
    info: Info, parts: Iterable[Part] = (), lean_files: Mapping[str, int] | None = None
) -> Graph:
    """info: note id -> record (notegraph.build_info); parts: KG part rows; lean_files: stem -> time (only used to
    know which stems exist when the notes were parsed without an index)."""
    g = Graph()
    keep = {n for n, x in info.items() if not is_inventory(x) or landed_stems(x)}
    lean_count: Counter[str] = Counter(
        st for n in keep for st in set(info[n].get("lean", ()))
    )
    for u in keep:
        x = info[u]
        for v in x.get("cites", ()):
            if v in keep and v != u:
                g.cites[u].add(v)
                g.add(u, v, W_CITE, "cite")
        land = landed_stems(x)
        for st in land:
            g.add(u, "L:" + st, W_LAND, "landed")
        lean = x.get("lean", ())
        if not land and len(lean) <= LEAN_MENTION_MAX:
            for st in lean:
                if lean_count[st] <= LEAN_HUB:
                    g.add(u, "L:" + st, W_LEAN, "lean")
    # parts
    rows = [p for p in parts if p.get("id")]
    by_thread = {p.get("thread", ""): p["id"] for p in rows if p.get("thread")}
    named: dict[str, set[str]] = defaultdict(set)
    for n in keep:
        for pid in info[n].get("parts_in_body", ()):
            named[pid].add(n)
        if info[n].get("part"):
            named[info[n]["part"]].add(n)
    for p in rows:
        pid = p["id"]
        notes = (set(NID.findall(p.get("goal") or "")) & keep) | named.get(pid, set())
        lf = p.get("lean_file") or ""
        stem = os.path.basename(lf)[:-5] if lf.endswith(".lean") else ""
        src = [
            by_thread.get(_thread_of(s.get("href", ""))) for s in p.get("sources") or ()
        ]
        src_ids = [s for s in src if s and s != pid]
        links = len(notes) + bool(stem) + len(src_ids)
        if links < 2 and not (notes and src_ids):
            continue
        for n in notes:
            g.add("P:" + pid, n, W_PART, "part")
        if stem and (lean_count[stem] <= LEAN_HUB or p.get("status") == "done"):
            g.add("P:" + pid, "L:" + stem, W_PARTLEAN, "partlean")
        for s in src_ids:
            g.add("P:" + pid, "P:" + s, W_THREAD, "thread")
    return g


def support(g: Graph) -> dict[tuple[str, str], int]:
    """Common neighbours of each edge's ends, hubs (degree > HUB_DEG) not counted."""
    small = {n: {m for m in nb if len(g.adj[m]) <= HUB_DEG} for n, nb in g.adj.items()}
    return {(a, b): len(small[a] & small[b]) for (a, b) in g.w}


def weights(g: Graph, info: Info) -> dict[tuple[str, str], float]:
    sup = support(g)
    out = {}
    for (a, b), w in g.w.items():
        s = sup[(a, b)]
        x = w * (1.0 + min(s, 3))
        if g.kind[(a, b)] == "cite":
            ta, tb = info[a].get("t") or 0, info[b].get("t") or 0
            if ta and tb and abs(ta - tb) > OLD_GAP_DAYS * DAY:
                x *= 0.5
            if s == 0:
                x *= 0.5
        hub = max(len(g.adj[a]), len(g.adj[b]))
        if hub > HUB_DEG:
            x /= math.sqrt(hub / HUB_DEG)
        out[(a, b)] = x
    return out


def louvain(
    nodes: Iterable[str],
    wedges: Mapping[tuple[str, str], float],
    seed: int | None = None,
    res: float | None = None,
) -> dict[str, int]:
    """Louvain modularity communities (deterministic: sorted nodes, seeded shuffle). -> node -> community index."""
    rnd = random.Random(SEED if seed is None else seed)
    res = RES if res is None else res
    order_nodes = sorted(nodes)
    idx = {n: i for i, n in enumerate(order_nodes)}
    adj: list[dict[int, float]] = [defaultdict(float) for _ in order_nodes]
    for (a, b), w in sorted(wedges.items()):
        if a in idx and b in idx and a != b:
            i, j = idx[a], idx[b]
            adj[i][j] += w
            adj[j][i] += w
    member = list(range(len(order_nodes)))
    while True:
        n = len(adj)
        k = [sum(a.values()) for a in adj]
        m2 = sum(k) or 1.0
        com = list(range(n))
        tot = k[:]
        moved, improved = True, False
        order = list(range(n))
        while moved:
            moved = False
            rnd.shuffle(order)
            for i in order:
                ci = com[i]
                links: dict[int, float] = defaultdict(float)
                for j, w in adj[i].items():
                    if j != i:
                        links[com[j]] += w
                tot[ci] -= k[i]
                best, bg = ci, links.get(ci, 0.0) - res * tot[ci] * k[i] / m2
                for c, w in links.items():
                    gain = w - res * tot[c] * k[i] / m2
                    if gain > bg + 1e-12:
                        best, bg = c, gain
                tot[best] += k[i]
                if best != ci:
                    com[i] = best
                    moved = improved = True
        if not improved:
            break
        ren = {c: r for r, c in enumerate(sorted(set(com)))}
        com = [ren[c] for c in com]
        nadj: list[dict[int, float]] = [defaultdict(float) for _ in ren]
        for i in range(n):
            for j, w in adj[i].items():
                nadj[com[i]][com[j]] += w
        member = [com[s] for s in member]
        adj = nadj
    return {order_nodes[i]: member[i] for i in range(len(order_nodes))}


def communities(
    nodes: set[str],
    wedges: Mapping[tuple[str, str], float],
    max_size: int | None = None,
    depth: int = 0,
) -> list[set[str]]:
    """Louvain, then each community larger than max_size split again on its own subgraph (up to 6 levels). A blob
    that stays whole at the base resolution is retried at 2x to 16x (one-author slice series do that)."""
    max_size = MAX_SIZE if max_size is None else max_size
    groups: dict[int, set[str]] = defaultdict(set)
    for mult in (1, 2, 4, 8, 16) if depth else (1,):
        groups.clear()
        for n, c in louvain(nodes, wedges, res=RES * mult).items():
            groups[c].add(n)
        if len(groups) > 1:
            break
    out: list[set[str]] = []
    for grp in groups.values():
        if len(grp) > max_size and depth < 6 and (len(groups) > 1 or depth == 0):
            sub = {e: w for e, w in wedges.items() if e[0] in grp and e[1] in grp}
            out.extend(communities(grp, sub, max_size, depth + 1))
            continue
        out.append(grp)
    return out


def merge(
    groups: list[set[str]],
    wedges: Mapping[tuple[str, str], float],
    alpha: float | None = None,
    max_size: int | None = None,
) -> list[set[str]]:
    """Undo over-splitting: join two communities when the weight between them is at least alpha times the smaller
    one's internal weight and the union stays within max_size (strongest pair first, repeated). Louvain cuts a long
    chain into neighbouring pieces; a line is often a path across two or three of them."""
    alpha = MERGE_ALPHA if alpha is None else alpha
    max_size = MERGE_MAX if max_size is None else max_size
    gid = {n: i for i, grp in enumerate(groups) for n in grp}
    members: dict[int, set[str]] = {i: set(grp) for i, grp in enumerate(groups)}
    inner: dict[int, float] = defaultdict(float)
    cut: dict[tuple[int, int], float] = defaultdict(float)
    for (a, b), w in wedges.items():
        i, j = gid.get(a), gid.get(b)
        if i is None or j is None:
            continue
        if i == j:
            inner[i] += w
        else:
            cut[(min(i, j), max(i, j))] += w
    while True:
        best, bk = 0.0, None
        for (i, j), w in cut.items():
            if len(members[i]) + len(members[j]) > max_size:
                continue
            r = w / max(1e-9, min(inner[i], inner[j]))
            if r >= alpha and r > best:
                best, bk = r, (i, j)
        if bk is None:
            break
        i, j = bk
        members[i] |= members.pop(j)
        inner[i] += inner.pop(j, 0.0) + cut.pop((i, j))
        for x, y in [e for e in cut if j in e]:
            w = cut.pop((x, y))
            o = x if y == j else y
            if o != i:
                cut[(min(i, o), max(i, o))] += w
    return [members[i] for i in sorted(members)]


def _date(ms: int) -> str:
    return time.strftime("%Y-%m-%d", time.gmtime(ms / 1000)) if ms else ""


def label(
    members: set[str],
    g: Graph,
    info: Info,
    parts: Mapping[str, Part],
    lean_files: Mapping[str, int],
) -> dict[str, Any]:
    notes = sorted(m for m in members if m in info)
    lean = sorted(m[2:] for m in members if m.startswith("L:"))
    pids = sorted(m[2:] for m in members if m.startswith("P:"))
    S = set(notes)
    indeg: Counter[str] = Counter()
    succ: Counter[str] = Counter()
    for u in notes:
        for v in g.cites.get(u, ()):
            if v in S:
                indeg[v] += 1
                succ[v] += 1
    authors: Counter[str] = Counter(info[n].get("author", "?") for n in notes)
    ts = [
        int(info[n].get("t") or 0)
        for n in notes
        if info[n].get("t") and not info[n].get("approx_t")
    ]

    def key(n: str) -> tuple[int, int, str]:
        return (indeg[n], int(info[n].get("t") or 0), n)

    real = [n for n in notes if not is_process(info[n])] or notes
    goal_id = max(real, key=key) if real else ""
    sinks = [n for n in real if not succ[n]]
    newest = (
        max(sinks or real, key=lambda n: (int(info[n].get("t") or 0), n))
        if notes
        else ""
    )
    open_parts = [p for p in pids if parts.get(p, {}).get("status") in OPEN_STATUS]
    landings = [
        st
        for st in lean
        if any(g.kind.get(_k(n, "L:" + st)) in ("landed", "partlean") for n in members)
    ]
    landed = sorted(set(landings) | {st for st in lean if st in lean_files})
    if open_parts:
        status, open_link = "open", "P:" + open_parts[-1]
    else:
        open_link = newest
        last = info[newest].get("title", "") if newest else ""
        status = "no-go" if NOGO.search(last) else "landed" if landed else "open"
    internal = sum(1 for u in notes for v in g.cites.get(u, ()) if v in S)
    roots = sources(S, g, info)
    root_lean = sorted(
        {st for r in roots for st in landed_stems(info[r])} - set(landed)
    )
    outside = sum(
        1
        for v in notes
        for u in g.adj.get(v, ())
        if u in info and u not in S and v in g.cites.get(u, ())
    )
    cross = sum(
        1
        for u in notes
        for v in g.cites.get(u, ())
        if v in S and info[u].get("author") != info[v].get("author")
    )
    eff = effective(authors)
    score = (
        3 * math.sqrt(cross)
        + math.sqrt(internal)
        + 4 * math.log2(1 + min(len(landed), LEAN_CAP))
        + 4 * (eff - 1)
        + 3 * math.log1p(outside)
    ) * min(1.0, eff / 2)
    return {
        "goal": " ".join((info[goal_id].get("title", "") if goal_id else "").split()),
        "goal_id": goal_id,
        "status": status,
        "open_link": open_link,
        "open_title": " ".join(info[open_link].get("title", "").split())
        if open_link in info
        else "",
        "contributors": authors.most_common(),
        "lean": landed,
        "parts": pids,
        "open_parts": open_parts,
        "spine": spine(S, g, info),
        "roots": roots,
        "root_lean": root_lean,
        "notes": sorted(notes, key=lambda n: (int(info[n].get("t") or 0), n)),
        "first": _date(min(ts)) if ts else "",
        "last": _date(max(ts)) if ts else "",
        "size": len(members),
        "internal_cites": internal,
        "cross_author_cites": cross,
        "outside_cites": outside,
        "score": round(score, 2),
    }


def sources(S: set[str], g: Graph, info: Info, k: int | None = None) -> list[str]:
    """Where a thread started, outside it (a note sits in one thread only, so a criterion that seeded several lines
    is listed as a root of each): first the notes its own Lean receipts were landed from; then Lean receipts it
    cites, each with the note it was landed from; then notes that at least 2 of its notes cite (not hubs)."""
    k = ROOTS if k is None else k

    def out(u: str) -> list[str]:
        return sorted(v for v in g.cites.get(u, ()) if v not in S and v in info)

    land = [v for u in sorted(S) if landed_stems(info[u]) for v in out(u)]
    for u in sorted(S):
        for r in out(u):
            if landed_stems(info[r]):
                land += [r, *out(r)[:2]]
    land = list(dict.fromkeys(land))
    c: Counter[str] = Counter(v for u in S for v in out(u))
    ok = [
        v for v, n in c.items() if n >= 2 and len(g.adj[v]) <= HUB_DEG and v not in land
    ]
    ok.sort(key=lambda v: (-c[v], -int(info[v].get("t") or 0), v))
    picked = land[:k]
    picked += ok[: max(0, k - len(picked))]
    return sorted(picked, key=lambda v: (int(info[v].get("t") or 0), v))


def spine(S: set[str], g: Graph, info: Info, cap: int = 12) -> list[str]:
    """Longest citation chain inside the thread, oldest first (the line's backbone; ties go to the newer end)."""

    def t(n: str) -> tuple[int, str]:
        return (int(info[n].get("t") or 0), n)

    order = sorted(S, key=t)
    best: dict[str, tuple[int, str]] = {}
    for u in order:
        prev = [v for v in g.cites.get(u, ()) if v in S and t(v) < t(u)]
        if prev:
            v = max(prev, key=lambda v: (best[v][0], t(v)))
            best[u] = (best[v][0] + 1, v)
        else:
            best[u] = (1, "")
    if not best:
        return []
    end = max(order, key=lambda n: (best[n][0], t(n)))
    chain = [end]
    while best[chain[-1]][1]:
        chain.append(best[chain[-1]][1])
    chain.reverse()
    return chain if len(chain) <= cap else [*chain[:2], "...", *chain[-(cap - 3) :]]


def effective(c: Counter[str]) -> float:
    """exp(entropy) of the contributor counts: 1 for one author, k for k equal ones (a 29-to-1 thread is ~1.2)."""
    tot = sum(c.values())
    if not tot:
        return 0.0
    return math.exp(-sum(v / tot * math.log(v / tot) for v in c.values() if v))


def _k(a: str, b: str) -> tuple[str, str]:
    return (a, b) if a < b else (b, a)


def extract(
    info: Info,
    parts: Iterable[Part] = (),
    lean_files: Mapping[str, int] | None = None,
    min_nodes: int | None = None,
    max_size: int | None = None,
) -> list[dict[str, Any]]:
    """-> threads, best first. Each keeps at least min_nodes nodes and 2 authors or 1 Lean landing."""
    rows = list(parts)
    min_nodes = MIN_NODES if min_nodes is None else min_nodes
    lean_files = lean_files or {}
    g = build_graph(info, rows, lean_files)
    wd = weights(g, info)
    by_id = {p["id"]: p for p in rows if p.get("id")}
    out = []
    for grp in merge(communities(g.nodes(), wd, max_size), wd):
        if len(grp) < min_nodes or not any(m in info for m in grp):
            continue
        lab = label(grp, g, info, by_id, lean_files)
        if len(lab["contributors"]) < 2 and not lab["lean"]:
            continue
        out.append(lab)
    out.sort(key=lambda t: (-t["score"], t["goal_id"]))
    for i, t in enumerate(out, 1):
        t["rank"] = i
    return out


def find(threads: list[dict[str, Any]], ids: Iterable[str]) -> dict[int, list[str]]:
    """rank -> which of ids it holds (for checking that a known chain came out as one thread)."""
    want = set(ids)
    out: dict[int, list[str]] = {}
    for t in threads:
        held = (
            set(t["notes"]) | set(t.get("roots", ())) | {"P:" + p for p in t["parts"]}
        )
        held |= {"L:" + s for s in t["lean"] + t.get("root_lean", [])}
        hit = sorted(want & held)
        if hit:
            out[t["rank"]] = hit
    return out


def digest(threads: list[dict[str, Any]], n: int = 20) -> str:
    lines = [f"# Threads: top {min(n, len(threads))} of {len(threads)}", ""]
    for t in threads[:n]:
        who = ", ".join(f"{a} {c}" for a, c in t["contributors"][:5])
        lines.append(f"## {t['rank']}. {t['goal'][:110]}")
        lines.append(
            f"- {t['status']} · {t['first']} to {t['last']} · {len(t['notes'])} notes, "
            f"{len(t['lean'])} Lean, {len(t['parts'])} parts · score {t['score']}"
        )
        lines.append(f"- goal {t['goal_id']} · contributors: {who}")
        if t["lean"]:
            lines.append(
                "- Lean: "
                + ", ".join(t["lean"][:8])
                + (" ..." if len(t["lean"]) > 8 else "")
            )
        if len(t.get("spine", ())) > 2:
            lines.append("- spine: " + " -> ".join(t["spine"]))
        if t.get("roots"):
            extra = (
                f" (landed {', '.join(t['root_lean'][:4])})"
                if t.get("root_lean")
                else ""
            )
            lines.append("- builds on: " + " ".join(t["roots"]) + extra)
        lines.append(f"- open link: {t['open_link']} {t['open_title'][:90]}".rstrip())
        lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------- loading


def load_parts(path: str | None = None) -> list[dict[str, Any]]:
    p = path or os.path.join(str(paths.data_path("kg_raw", quiet=True)), "parts.json")
    if not os.path.exists(p):
        return []
    with open(p, encoding="utf-8") as fh:
        rows = json.load(fh)
    return rows if isinstance(rows, list) else []


def load_lean(path: str | None = None) -> dict[str, int]:
    p = path or os.path.join(
        str(paths.data_path("lean_cache", quiet=True)), "index.json"
    )
    if not os.path.exists(p):
        return {}
    with open(p, encoding="utf-8") as fh:
        files = json.load(fh).get("files", [])
    out: dict[str, int] = {}
    for f in files:
        path_ = f.get("path", "")
        if path_.endswith(".lean"):
            out.setdefault(os.path.basename(path_)[:-5], int(f.get("updated_at") or 0))
    return out


SINGLE_HEAD = re.compile(
    r'<a id="(n-[0-9a-f]{10})"></a>\*([^·]*)·\s*@(\S+)(?: via ([^·*]*))?(?:·\s*([^*]*))?\*'
)


def scan_single(folder: str) -> dict[str, dict[str, Any]]:
    """Notes fetched one at a time (log/notes_cache/_single/<id>.md): often newer than the channel pages.
    -> pages in notegraph.scan_pages' shape."""
    out: dict[str, dict[str, Any]] = {}
    if not os.path.isdir(folder):
        return out
    for fn in sorted(os.listdir(folder)):
        if not fn.endswith(".md"):
            continue
        with open(os.path.join(folder, fn), encoding="utf-8", errors="replace") as fh:
            txt = fh.read()
        m = SINGLE_HEAD.search(txt)
        if not m:
            continue
        chan = re.search(r"<!--channel:([a-z0-9-]+)-->", txt)
        title = re.findall(r"^## (.+)$", txt[: m.start()], re.M)
        out[m.group(1)] = {
            "title": title[-1].strip() if title else "",
            "chan": chan.group(1) if chan else "",
            "page": "_single",
            "time": m.group(2).strip(),
            "author": m.group(3),
            "model": (m.group(5) or "").strip(),
            "body": txt[m.end() :],
        }
    return out


def load_info(
    cache: str | None = None,
    meta: str | None = None,
    lean: Mapping[str, int] | None = None,
) -> dict[str, dict[str, Any]]:
    """Notes from the local cache (channel pages, then single fetches the pages lack), process notes included."""
    from principia import notetop

    m = meta or os.path.join(str(paths.data_path("kg_raw", quiet=True)), "notes.json")
    meta_path = m if os.path.exists(m) else None
    info, _book = notetop.load(cache, meta_path)
    ng = notetop._kg()
    folder = os.path.join(cache or str(paths.data_path("notes_cache")), "_single")
    pages = {k: v for k, v in scan_single(folder).items() if k not in info}
    if pages:
        stems = dict.fromkeys(lean if lean is not None else load_lean(), "")
        info.update(ng.build_info(pages, ng.load_meta(meta_path), stems))
    for x in info.values():
        x.pop("fb", None)
    return info


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="principia threads",
        description="Fruitful lines of work (chains of notes, parts and Lean landings) found in the local KG data.",
    )
    sub = ap.add_subparsers(dest="cmd")
    ex = sub.add_parser(
        "extract", help="detect threads; write JSON and a Markdown digest"
    )
    ex.add_argument(
        "--out", help="JSON path (default work/kg/threads.json in the data root)"
    )
    ex.add_argument("--md", help="digest path (default next to --out, .md)")
    ex.add_argument("--top", type=int, default=20, help="threads in the digest")
    ex.add_argument(
        "--print", action="store_true", help="print the digest instead of the paths"
    )
    ex.add_argument("--find", help="comma-separated ids: say which threads hold them")
    ex.add_argument("--cache", help="notes cache dir")
    ex.add_argument("--meta", help="work/kg/raw/notes.json path")
    ex.add_argument("--parts", help="work/kg/raw/parts.json path")
    ex.add_argument("--lean-index", help="log/lean_cache/index.json path")
    a = ap.parse_args(argv)
    if a.cmd != "extract":
        ap.print_help()
        return 0 if a.cmd is None else 2
    lean = load_lean(a.lean_index)
    info = load_info(a.cache, a.meta, lean)
    if not info:
        print(
            "principia threads: no cached notes (run: ./p notes scan)", file=sys.stderr
        )
        return 1
    threads = extract(info, load_parts(a.parts), lean)
    out = a.out or os.path.join(
        str(paths.data_path("kg_raw", quiet=True)), "..", "threads.json"
    )
    out = os.path.normpath(out)
    md = a.md or os.path.splitext(out)[0] + ".md"
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(
            {"made": int(time.time()), "threads": threads},
            fh,
            ensure_ascii=False,
            indent=0,
        )
    text = digest(threads, a.top)
    with open(md, "w", encoding="utf-8") as fh:
        fh.write(text + "\n")
    if a.find:
        for rank, hit in sorted(find(threads, a.find.split(",")).items()):
            print(f"thread {rank}: {' '.join(hit)}")
    if a.print:
        print(text)
    else:
        print(f"{len(threads)} threads -> {out}, top {a.top} -> {md}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
