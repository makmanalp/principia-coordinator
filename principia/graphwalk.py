"""Entity graph over the unified index and personalized PageRank walks on it (backlog #352 step 1, #196 first product).

The graph is read-only from unified.sqlite: records are nodes keyed by canonical id (records.cid, the same entity under
several sources collapses to one node); `links` rows (refs, mentions, bridges) are edges. A link target that is not a record
(a part, a Lean declaration, a repo) becomes a bare node named by its link id. Resolution of a link target: record id,
then xref (external id -> cid), then idmap (scheme:value -> record).

`ppr` is a random walk with restart over dict-of-lists adjacency (stdlib only). `expand` gives the related list of
`lit --expand`; `leans_on` the papers the project's notes lean on. Standard library only.
"""

from __future__ import annotations

import json
import re
import sqlite3
import time
from dataclasses import dataclass, field
from pathlib import Path

from principia import works

ALPHA = 0.2  # restart probability
ITERS = 25
TOL = 1e-7
RELS = (
    "refs",
    "mentions",
    "bridges",
)  # edge relations loaded by default (stacks formalizes/part_of are noise here)
PAPER_SRC = {"corpus", "oam", "fm", "fc", "sc", "ccc", "md", "pa", "atlas", "aac"}


def edge_kind(rel: str, s_src: str, d_src: str) -> str:
    """Readable edge kind from the relation and the two end sources: cites, note->paper, note->note, ..."""

    def cls(src: str) -> str:
        if src == "notes":
            return "note"
        if src == "work":
            return "memo"
        if src in PAPER_SRC:
            return "paper"
        if src == "principia":
            return "part"
        return "ext"

    if rel == "refs":
        return "cites"
    return f"{cls(s_src)}->{cls(d_src)}"


@dataclass
class Graph:
    """Nodes 0..n-1; `out[u]` / `inn[u]` are (neighbour, kind-code) lists; `kinds` decodes the codes."""

    cids: list[str] = field(default_factory=list)
    rids: list[str] = field(
        default_factory=list
    )  # representative record id (or the bare link id)
    srcs: list[str] = field(
        default_factory=list
    )  # representative source ("" for a bare node)
    out: list[list[tuple[int, int]]] = field(default_factory=list)
    inn: list[list[tuple[int, int]]] = field(default_factory=list)
    kinds: list[str] = field(default_factory=list)
    index: dict[str, int] = field(
        default_factory=dict
    )  # cid, record id and xref id -> node
    load_seconds: float = 0.0
    unresolved: int = 0

    def node(self, key: str) -> int | None:
        return self.index.get(key)

    def add_node(self, cid: str, rid: str, src: str) -> int:
        i = len(self.cids)
        self.cids.append(cid)
        self.rids.append(rid)
        self.srcs.append(src)
        self.out.append([])
        self.inn.append([])
        self.index[cid] = i
        return i

    def add_edge(self, u: int, v: int, kind: str) -> None:
        if u == v:
            return
        try:
            k = self.kinds.index(kind)
        except ValueError:
            k = len(self.kinds)
            self.kinds.append(kind)
        self.out[u].append((v, k))
        self.inn[v].append((u, k))

    def counts(self) -> dict[str, dict[str, int]]:
        nodes: dict[str, int] = {}
        for s in self.srcs:
            nodes[s or "bare"] = nodes.get(s or "bare", 0) + 1
        edges: dict[str, int] = {}
        for lst in self.out:
            for _, k in lst:
                edges[self.kinds[k]] = edges.get(self.kinds[k], 0) + 1
        return {"nodes": nodes, "edges": edges}

    def neighbours(self, u: int, directed: bool = False) -> list[int]:
        nb = [v for v, _ in self.out[u]]
        if not directed:
            nb += [v for v, _ in self.inn[u]]
        return nb

    def ppr(
        self,
        seeds: dict[int, float] | list[int],
        alpha: float = ALPHA,
        iters: int = ITERS,
        tol: float = TOL,
        directed: bool = False,
    ) -> dict[int, float]:
        """Personalized PageRank: restart distribution `seeds` (weights are normalised), walk mass per node.

        Undirected by default (cites both ways); `directed=True` follows out-edges only. A dangling node returns its mass to
        the seeds. The result sums to 1 (up to `tol`)."""
        if not isinstance(seeds, dict):
            seeds = {s: 1.0 for s in seeds}
        tot = sum(seeds.values())
        if not seeds or tot <= 0:
            return {}
        s = {u: w / tot for u, w in seeds.items()}
        p = dict(s)
        for _ in range(iters):
            nxt: dict[int, float] = {}
            dangling = 0.0
            for u, m in p.items():
                nb = self.neighbours(u, directed)
                if not nb:
                    dangling += m
                    continue
                share = (1 - alpha) * m / len(nb)
                for v in nb:
                    nxt[v] = nxt.get(v, 0.0) + share
            for u, w in s.items():
                nxt[u] = nxt.get(u, 0.0) + (alpha + (1 - alpha) * dangling) * w
            diff = sum(abs(nxt.get(u, 0.0) - p.get(u, 0.0)) for u in set(nxt) | set(p))
            p = nxt
            if diff < tol:
                break
        return p


_CACHE: dict[tuple[str, int], Graph] = {}


def works_on(path: str) -> bool:
    """The ledger names records of the registered index only; another index (a test's) is walked per cid."""
    from principia import paths

    try:
        return (
            Path(path).resolve()
            == Path(paths.data_path("unified_db", quiet=True)).resolve()
        )
    except OSError:
        return False


def load(
    path: str | Path | None = None,
    rels: tuple[str, ...] = RELS,
    members: works.Membership | None = None,
) -> Graph:
    """Load (and cache per process) the entity graph from the unified index, read-only."""
    from principia import unified

    p = str(path or unified.db_path())
    key = (p, int(Path(p).stat().st_mtime_ns) ^ hash(rels))
    if key in _CACHE and members is None:
        return _CACHE[key]
    t0 = time.time()
    g = Graph()
    db = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
    try:
        rid2n: dict[str, int] = {}
        mem = members or (works.membership() if works_on(p) else works.Membership())
        for rid, src, cid in db.execute("SELECT id, source, cid FROM records"):
            own = cid or rid
            cid = (
                mem.work_of(rid) or own
            )  # one node per work; records outside the ledger keep their cid
            n = g.index.get(cid)
            if n is None:
                n = g.add_node(cid, rid, src)
            elif (
                (g.srcs[n] not in PAPER_SRC and src in PAPER_SRC)
                or (
                    src in PAPER_SRC
                    and g.srcs[n] in PAPER_SRC
                    and mem.rank(rid) < mem.rank(g.rids[n])
                )
            ):  # prefer a paper record, then the best copy of the work, as the representative
                g.rids[n], g.srcs[n] = rid, src
            rid2n[rid] = n
            rid2n.setdefault(
                own, n
            )  # the record's own cid still names its node (links and xref use it)
        g.index.update(rid2n)
        for cid, rid in db.execute("SELECT cid, rid FROM xref"):
            if cid in g.index and rid not in g.index:
                g.index[rid] = g.index[cid]
        idm = {
            f"{s}:{v}": r
            for s, v, r in db.execute(
                "SELECT scheme, value, rid FROM idmap WHERE scheme != 'lean'"
            )
        }

        def resolve(x: str) -> int:
            n = g.index.get(x)
            if n is None and x in idm:
                n = g.index.get(idm[x])
            if n is None:
                g.unresolved += 1
                n = g.add_node(x, x, "")
                g.index[x] = n
            return n

        q = f"SELECT src, rel, dst FROM links WHERE rel IN ({','.join('?' * len(rels))})"
        seen: set[tuple[int, int]] = set()
        for s, rel, d in db.execute(q, rels):
            u, v = resolve(s), resolve(d)
            if (u, v) in seen or u == v:
                continue
            seen.add((u, v))
            g.add_edge(u, v, edge_kind(rel, g.srcs[u], g.srcs[v]))
    finally:
        db.close()
    g.load_seconds = time.time() - t0
    if members is None:
        _CACHE[key] = g
    return g


# --------------------------------------------------------------------------- --expand


def _label(g: Graph, seed: int, nb: int) -> str:
    """The neighbour's role towards the hit: the direct edge kind with its direction, else '2+ hops'."""
    out_roles = {
        "cites": "cited by the hit",
        "note->paper": "mentioned in the hit",
        "note->note": "linked from the hit",
    }
    in_roles = {
        "cites": "cites the hit",
        "note->paper": "note mentioning the hit",
        "note->note": "note linking to the hit",
    }
    for v, k in g.out[seed]:
        if v == nb:
            return out_roles.get(g.kinds[k], g.kinds[k] + " from the hit")
    for u, k in g.inn[seed]:
        if u == nb:
            return in_roles.get(g.kinds[k], g.kinds[k] + " to the hit")
    return "2+ hops"


def _norm_title(t: str) -> str:
    """Title folded for duplicate checks: lower case, alphanumerics only."""
    return re.sub(r"[^a-z0-9]+", " ", t.lower()).strip()


_SENT = re.compile(r"(?<=[.!?])\s+")


def _context(text: str, keys: list[str]) -> str:
    """The sentence of `text` mentioning any of `keys` (id or title fragments), else ''."""
    flat = " ".join((text or "").split())
    low = flat.lower()
    for k in keys:
        if k and len(k) >= 4 and k.lower() in low:
            for sent in _SENT.split(flat):
                if k.lower() in sent.lower():
                    return sent[:300]
    return ""


def expand(
    hits: list[dict],
    query: str = "",
    k: int = 5,
    cap: int = 3,
    total: int = 10,
    g: Graph | None = None,
    db_path: str | None = None,
) -> dict:
    """Related list for the top-`k` main hits (walk from the hits, neighbours not already in the list).

    Returns {"related": [...flat, ranked by walk mass...], "linked": {hit id: [ids of other main hits linked to it]}}.
    Each related item: id, title, source, mass, via [(hit rank 1-based, edge label)], snippet, snippet_label. At most `cap`
    per seed and `total` overall; query relevance only reorders neighbours of equal mass band, never gates."""
    from principia import unified

    g = g or load(db_path)
    seeds: list[tuple[int, int]] = []  # (rank, node)
    for i, h in enumerate(hits[:k], 1):
        n = g.node(h.get("id_curie") or "") if h.get("id_curie") else None
        for key in (h["id"], h.get("parent") or ""):  # a statement hangs off its paper
            if n is None and key:
                n = g.node(key)
        if n is not None:
            seeds.append((i, n))
    main_nodes = {
        n for h in hits if (n := g.node(h.get("id_curie") or h["id"])) is not None
    }
    if not seeds:
        return {"related": [], "linked": {}}
    per_seed = {n: g.ppr([n], iters=8) for _, n in seeds}
    mass: dict[int, float] = {}
    for m in per_seed.values():
        for u, w in m.items():
            mass[u] = mass.get(u, 0.0) + w / len(seeds)
    rank_of = {n: i for i, n in seeds}
    linked: dict[str, list[int]] = {}
    for (
        i,
        n,
    ) in seeds:  # a main hit directly linked to another main hit: a note on that hit
        for v in g.neighbours(n):
            if v in main_nodes and v != n and v in rank_of:
                linked.setdefault(hits[i - 1]["id"], []).append(rank_of[v])
    cand = [(w, u) for u, w in mass.items() if u not in main_nodes and g.srcs[u] != ""]
    cand.sort(reverse=True)
    taken: dict[int, int] = {}
    picked: list[tuple[float, int, int]] = []
    main_titles = {_norm_title(h.get("title") or "") for h in hits} - {""}
    title_of = {}
    with (
        unified.Index(db_path) as tix
    ):  # a neighbour that is another copy of a listed work (same title) is a duplicate
        for _w, u in cand[: 40 * max(total, 1)]:
            r0 = tix.db.execute(
                "SELECT title FROM records WHERE id=?", (g.rids[u],)
            ).fetchone()
            title_of[u] = _norm_title(r0["title"] or "") if r0 is not None else ""
    for w, u in cand:
        if title_of.get(u) and any(
            len(title_of[u]) >= 20
            and len(mt) >= 20
            and (title_of[u] in mt or mt in title_of[u])
            for mt in main_titles
        ):
            continue
        owner = max(seeds, key=lambda sn: per_seed[sn[1]].get(u, 0.0))
        if taken.get(owner[1], 0) >= cap:
            continue
        taken[owner[1]] = taken.get(owner[1], 0) + 1
        picked.append((w, u, owner[0]))
        if len(picked) >= total:
            break
    terms = unified.terms_of(query) if query else []
    related: list[dict] = []
    with unified.Index(db_path) as ix:
        for w, u, owner_rank in picked:
            rid = g.rids[u]
            r = ix.db.execute("SELECT * FROM records WHERE id=?", (rid,)).fetchone()
            via = []
            for rank, sn in seeds:
                if per_seed[sn].get(u, 0.0) > 0.0 and (
                    rank == owner_rank
                    or per_seed[sn].get(u, 0.0)
                    >= 0.5 * per_seed[seeds[owner_rank - 1][1]].get(u, 0.0)
                ):
                    via.append({"rank": rank, "edge": _label(g, sn, u)})
            via.sort(key=lambda d: (d["rank"] != owner_rank, d["rank"]))
            snippet, label = "", ""
            if r is not None:
                text = r["text"] or ""
                seed_row = ix.db.execute(
                    "SELECT title, text, ids FROM records WHERE id=?",
                    (hits[owner_rank - 1]["id"],),
                ).fetchone()
                if terms and any(t in text.lower() for t in terms):
                    snippet, label = unified.around(text, terms), "match"
                elif seed_row is not None:
                    keys = [rid.split(":", 1)[-1], (r["title"] or "")[:40]]
                    ctx = _context(seed_row["text"] or "", keys)
                    if ctx:
                        snippet, label = ctx, "cited in hit"
                    else:
                        akeys = [
                            hits[owner_rank - 1]["id"].split(":", 1)[-1],
                            (seed_row["title"] or "")[:40],
                        ]
                        ctx = _context(text, akeys)
                        if ctx:
                            snippet, label = ctx, "cites hit"
                if not snippet:
                    snippet, label = " ".join(text.split())[:240], "lead"
            related.append(
                {
                    "id": rid,
                    "title": (r["title"] if r is not None else rid),
                    "source": g.srcs[u],
                    "mass": round(w, 5),
                    "via": via,
                    "snippet": snippet,
                    "snippet_label": label,
                    "url": (r["url"] if r is not None else None),
                }
            )
    return {"related": related, "linked": linked}


def format_related(hits: list[dict], res: dict) -> list[str]:
    """Text lines: neighbours nested under their strongest seed, 'also via #m' for shared ones, 'linked to #k' notes."""
    lines: list[str] = []
    if not res["related"]:
        return lines
    lines.append(
        "related (graph neighbours of the top hits, not in the list above; ranked by walk mass):"
    )
    for rel in res["related"]:
        v = rel["via"] or [{"rank": 0, "edge": "?"}]
        also = ", ".join(f"#{x['rank']}" for x in v[1:])
        lines.append(f"  [{rel['source'] or 'ext'}] {rel['title'][:110]} | {rel['id']}")
        lines.append(
            f"      via #{v[0]['rank']}, {v[0]['edge']}"
            + (f"; also via {also}" if also else "")
            + f"  (mass {rel['mass']:.4f})"
        )
        if rel["snippet"]:
            lines.append(f"      {rel['snippet_label']}: {rel['snippet'][:240]}")
    for hid, ranks in res["linked"].items():
        lines.append(
            f"  note: {hid} is linked to "
            + ", ".join(f"#{r}" for r in sorted(set(ranks)))
        )
    return lines


def attach_json(hits: list[dict], res: dict) -> None:
    """Each hit gets related: [...] (the neighbours whose strongest seed it is), plus `linked_to` ranks."""
    by_rank: dict[int, list[dict]] = {}
    for rel in res["related"]:
        if rel["via"]:
            by_rank.setdefault(rel["via"][0]["rank"], []).append(rel)
    for i, h in enumerate(hits, 1):
        h["related"] = by_rank.get(i, [])
        if h["id"] in res["linked"]:
            h["linked_to"] = sorted(set(res["linked"][h["id"]]))


# --------------------------------------------------------------------------- leans-on (#196)


def leans_on(
    n: int = 30,
    author: str | None = "mali",
    g: Graph | None = None,
    db_path: str | None = None,
) -> dict:
    """Papers the project leans on: PPR (directed) seeded at the project's notes (author `author`, None = all notes).

    Edges followed: note->paper mentions and paper->paper cites. Each row: id, title, year, walk mass, note in-degree."""
    from principia import unified

    g = g or load(db_path)
    seeds: list[int] = []
    with unified.Index(db_path) as ix:
        for rid, authors in ix.db.execute(
            "SELECT id, authors FROM records WHERE source='notes'"
        ):
            if author is None or author in json.loads(authors or "[]"):
                u = g.node(rid)
                if u is not None:
                    seeds.append(u)
        note_nodes = set(seeds)
        t0 = time.time()
        mass = g.ppr(seeds, directed=True)
        walk_s = time.time() - t0
        rows = []
        for u, w in mass.items():
            if g.srcs[u] not in PAPER_SRC or u in note_nodes:
                continue
            indeg = sum(1 for v, _ in g.inn[u] if v in note_nodes)
            rows.append((w, indeg, u))
        rows.sort(reverse=True)
        out = []
        for w, indeg, u in rows[:n]:
            r = ix.db.execute(
                "SELECT title, year FROM records WHERE id=?", (g.rids[u],)
            ).fetchone()
            out.append(
                {
                    "id": g.rids[u],
                    "title": r["title"] if r else g.rids[u],
                    "year": r["year"] if r else None,
                    "mass": round(w, 6),
                    "notes": indeg,
                }
            )
    return {
        "seeds": len(seeds),
        "author": author,
        "walk_seconds": round(walk_s, 3),
        "load_seconds": round(g.load_seconds, 2),
        "papers": out,
    }


def leans_main(argv: list[str]) -> int:
    import argparse

    ap = argparse.ArgumentParser(
        prog="principia lit leans-on",
        description="papers the project's notes lean on (personalized PageRank from our notes)",
    )
    ap.add_argument("--n", type=int, default=30)
    ap.add_argument(
        "--author",
        default="mali",
        help="seed notes by this author handle (default mali)",
    )
    ap.add_argument(
        "--all-notes",
        action="store_true",
        help="seed from every project note, whoever wrote it",
    )
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    res = leans_on(a.n, None if a.all_notes else a.author)
    if a.json:
        print(json.dumps(res, ensure_ascii=False))
        return 0
    print(
        f"papers the project leans on (walk from {res['seeds']} notes by {res['author'] or 'anyone'}; load {res['load_seconds']} s, walk {res['walk_seconds']} s)"
    )
    for i, p in enumerate(res["papers"], 1):
        print(
            f"{i:3d}. {p['mass']:.5f}  notes={p['notes']:3d}  {(p['title'] or '')[:100]} ({p['year'] or '?'}) | {p['id']}"
        )
    return 0
