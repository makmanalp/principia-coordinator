"""Works linker: groups the index's manifestations (source records) into works. Offline, read-only; search reads the ledger through `membership()` (one hit per work).

Design: work/lit-design/IDS-WORKS-CONCEPTS.md sections 2.3 and 2.4 (migration steps 4 and 5).

  pass 0  normalise: citation strings -> title/authors, notices stripped, withheld titles = no title
  pass 1  strong ids (doi without version, arxiv, openalex W, zenodo, isbn): union-find, then an id-conflict check
  pass 2  scored title/author/year matching, blocked on rare title tokens, with guards that never auto-merge
  pass 3  fuzzy tier (queue only, never merged): same author surname and year within 2, token-set Jaccard on the title
          words with SequenceMatcher as tie-break. A pair sharing a boilerplate series suffix (one author's "... - E8
          Intelligence Research" reports) is dropped; a pair whose abstracts clearly differ is downgraded to a review row.
          The way to turn a fuzzy pair into a merge is a `same` line in the overrides file.

Overrides (work/lit/works-overrides.txt: `same A B`, `differ A B`, `role RID ROLE`) are applied before the passes. The ledger
(work/lit/works.tsv) keeps work ids stable across rebuilds; ids that merge redirect (work/lit/works-redirects.tsv).
"""

from __future__ import annotations

import argparse
import collections
import datetime
import difflib
import hashlib
import json
import re
import sqlite3
import sys
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path

from principia import paths
from principia.litkit import idents, textfold

STOP = set(
    "a an and the of on in for to with by from its is are as at via some new note remark remarks".split()
)
_CITE = re.compile(r"^(?P<au>.*?)\s*\((?P<y>\d{4})\)\s*(?P<t>.+)$")
_ROMAN = re.compile(
    r"^(?=[ivxl]+$)m{0,3}(cm|cd|d?c{0,3})(xc|xl|l?x{0,3})(ix|iv|v?i{0,3})$"
)
_NUMW = {
    "one",
    "two",
    "three",
    "four",
    "five",
    "six",
    "seven",
    "eight",
    "nine",
    "ten",
    "first",
    "second",
    "third",
}
COMPANION = re.compile(
    r"^\s*(?:(?:computational|electronic|online|supporting|verification)\s+)?"
    r"(code|data|code and data|scripts?|software|supplement\w*|dataset|appendix|lean (?:code|files))\b.*?\b(?:for|to)\b",
    re.I,
)
_DOI_VER = re.compile(
    r"^(10\.20944/preprints\d+\.\d+|10\.22541/au\.\d+|10\.21203/rs\.3\.rs-\d+)[./]v\d+$"
)
# repositories whose DOIs may differ between copies of one work, and `10.2307/` (JSTOR), an alias registrant of the publisher
REPO_PREFIX = (
    "10.5281/", "10.20944/", "10.22541/", "10.21203/", "10.31219/", "10.2139/ssrn", "10.13140/rg", "10.48550/",
    "10.24108/", "10.14293/", "10.36227/", "10.32388/", "10.2307/",
)  # fmt: skip
_NOTICES = (
    (re.compile(r"^\s*retracted article:\s*", re.I), "retracted"),
    (re.compile(r"\s*\((?:reprint|reprinted)\)\s*", re.I), "reprint"),
    (re.compile(r"^\s*erratum to:?\s*", re.I), "erratum"),
)
# a SICI-style DOI cut at its "<" ("10.1175/1520-0469(1983)040"): names a journal volume, not a work (three 1983 hail papers)
_SICI_CUT = re.compile(r"\(\d{4}\)\d{3}$")
AUTO_YEARS = 3
FUZZY_YEARS = 2
FUZZY_JACCARD = 0.7
FUZZY_RATIO = 0.55
SERIES_MIN = 3  # a trailing "- segment" repeated across this many records of one author is boilerplate, not a title
ABSTRACT_DIFFER = 0.12  # token Jaccard of two abstracts below this: the texts differ
_SEP = re.compile(r"\s+[\u2014\u2013-]\s+|:\s+")
# Only these subkinds join by title: a webpage (pa, fm) joins only by a shared id; repo docs, notes and Lean records
# are never loaded. A stub (source `missing`: cited, not held) is a paper and joins its held copies (Farmhand, 24 Dec).
PAPERISH = frozenset({"paper", "preprint", "manuscript"})
NOT_LOADED = ("github",)  # kind='work' sources that are not papers (repository docs)


@dataclass
class Manif:
    mid: str
    src: str
    title: str
    year: int | None
    au: list[str]
    ids: dict[str, list[str]]
    sub: str = ""
    cid: str = ""
    flags: frozenset[str] = frozenset()
    withheld: bool = False
    abstract: str = ""


@dataclass
class Edge:
    a: str
    b: str
    tier: str  # strong | override | score | fuzzy
    score: float
    how: str


@dataclass
class QueueRow:
    kind: str  # review | fuzzy | conflict | translation
    a: str
    b: str
    score: float
    why: str


@dataclass
class Result:
    manifs: dict[str, Manif]
    cluster: dict[str, str]  # mid -> cluster root (smallest mid)
    edges: list[Edge]
    queue: list[QueueRow]
    roles: dict[str, str] = field(default_factory=dict)


# ----------------------------------------------------------------------------------------------- pass 0: normalise
def strip_notices(title: str) -> tuple[str, frozenset[str]]:
    flags: set[str] = set()
    for rx, name in _NOTICES:
        if rx.search(title):
            flags.add(name)
            title = rx.sub(" ", title)
    return title.strip(), frozenset(flags)


def clean_title(t: str | None) -> str:
    t = re.sub(r"\$|\\[a-z]+|[{}]", " ", t or "")
    t = textfold.fold(t)
    t = re.sub(r"3\s*[xn]\s*\+\s*1", " 3x1 ", t)
    return " ".join(re.findall(r"[a-z0-9]+", t))


def is_withheld(t: str | None) -> bool:
    return (t or "").lstrip().lower().startswith("(title withheld")


def toks(t: str | None) -> list[str]:
    if is_withheld(t):
        return []
    return [w for w in clean_title(t).split() if w not in STOP]


def surname(a: str | None) -> str:
    a = textfold.fold(a or "").strip()
    if "," in a:
        a = a.split(",")[0]
    else:
        a = a.split()[-1] if a.split() else ""
    return re.sub(r"[^a-z]", "", a)


def surnames(au: list[str], n: int = 3) -> set[str]:
    return {s for s in (surname(x) for x in au[:n]) if len(s) > 1}


def make_manif(
    mid: str,
    src: str,
    title: str,
    year: int | None,
    au: list[str],
    ids: dict,
    sub: str = "",
    cid: str = "",
    abstract: str = "",
) -> Manif:
    """Pass 0 for one record: corpus citation strings ("A, B (2021) Title. Venue") become title and authors."""
    t = title or ""
    if src == "corpus":
        m = _CITE.match(t)
        if m:
            t = (
                m.group("t").rsplit(". ", 1)[0]
                if ". " in m.group("t")
                else m.group("t")
            )
            au = au or [x.strip() for x in m.group("au").split(",") if x.strip()]
    withheld = is_withheld(t)
    t, flags = strip_notices(t)
    return Manif(
        mid,
        src,
        t,
        year,
        list(au),
        dict(ids or {}),
        sub,
        cid,
        flags,
        withheld,
        abstract,
    )


def load_db(db_path: Path | str) -> list[Manif]:
    """Every kind='work' record of the unified index, read-only."""
    db = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        cols = {r[1] for r in db.execute("PRAGMA table_info(records)")}
        cid = "cid" if "cid" in cols else "''"
        text = "substr(text, 1, 2000)" if "text" in cols else "''"
        rows = db.execute(
            f"SELECT id, source, title, year, authors, ids, subkind, {cid}, {text} FROM records WHERE kind='work' "
            f"AND source NOT IN ({','.join('?' * len(NOT_LOADED))}) ORDER BY id",
            NOT_LOADED,
        ).fetchall()
    finally:
        db.close()
    return [
        make_manif(
            rid,
            src,
            title,
            year,
            json.loads(au or "[]"),
            json.loads(ids or "{}"),
            sub or "",
            cid or "",
            txt or "",
        )
        for rid, src, title, year, au, ids, sub, cid, txt in rows
    ]


# ----------------------------------------------------------------------------------------------- scoring and guards
def marks(ts: list[str]) -> set[str]:
    """Tokens that distinguish parts or variants: roman numerals, numbers, number words (3x1 excluded)."""
    return {
        w for w in ts if w != "3x1" and (_ROMAN.match(w) or w.isdigit() or w in _NUMW)
    } - {"1"}


def title_sim(a: str, b: str) -> float:
    ta, tb = toks(a), toks(b)
    if not ta or not tb:
        return 0.0
    if marks(ta) != marks(tb):
        return (
            0.0  # Part I vs II, Collatz XII vs IX, 10^10 vs 10^11: never the same work
        )
    sa, sb = " ".join(ta), " ".join(tb)
    r = difflib.SequenceMatcher(None, sa, sb).ratio()
    if len(sa) >= 30 and len(sb) >= 30 and (sa.startswith(sb) or sb.startswith(sa)):
        r = max(r, 0.95)  # truncated title (live cards cut titles)
    return r


def doi_work(d: str) -> str | None:
    """DOI minus the version suffix of versioned preprint registrants; None for arXiv DOIs (those are arXiv ids)."""
    d = (d or "").strip().lower()  # DOIs are case-insensitive
    if not d or d.startswith("10.48550/") or _SICI_CUT.search(d):
        return None
    m = _DOI_VER.match(d)
    return m.group(1) if m else d


def is_repo_doi(d: str) -> bool:
    return d.startswith(REPO_PREFIX)


def strong(ids: dict) -> list[str]:
    out = []
    for k, v in idents.strong_ids(ids):
        if k == "doi":
            v = doi_work(v)
            if v is None:
                continue
        out.append(f"{k}:{v}")
    return out


def _dois(m: Manif) -> set[str]:
    return {d for d in (doi_work(x) for x in m.ids.get("doi", [])) if d}


def id_only(m: Manif) -> bool:
    """A record that joins a work only through a shared id, never by its title: webpages and anything not a paper."""
    return m.src == "pa" or m.sub not in PAPERISH


def guard(a: Manif, b: Manif) -> str:
    """A reason this pair must never merge automatically ('' when no guard trips)."""
    if marks(toks(a.title)) != marks(toks(b.title)):
        return "different part/series marks"
    if bool(COMPANION.match(a.title)) != bool(COMPANION.match(b.title)):
        return "companion (code/data/supplement) vs work: link supplement_of, not same work"
    if ("erratum" in a.flags) != ("erratum" in b.flags):
        return "erratum vs paper"
    da = {d for d in _dois(a) if not is_repo_doi(d)}
    db = {d for d in _dois(b) if not is_repo_doi(d)}
    if (
        da and db and not da & db
    ):  # two publisher DOIs; repository DOIs (Zenodo, SSRN, ...) may differ between copies
        return f"different publisher DOIs {sorted(da)[0]} vs {sorted(db)[0]}"
    if id_only(a) or id_only(b):
        return "webpage joins only by id"
    return ""


def pair_score(a: Manif, b: Manif) -> tuple[str | None, float, str]:
    """Pass 2: -> (decision, score, reason); decision 'auto', 'review' or None."""
    s = title_sim(a.title, b.title)
    if s < 0.80:
        return None, s, ""
    g = guard(a, b)
    if g:
        return "review", s, g
    sa, sb = surnames(a.au), surnames(b.au)
    au = "match" if sa & sb else ("unknown" if not sa or not sb else "clash")
    reprint = "reprint" in a.flags or "reprint" in b.flags
    dy = abs(a.year - b.year) if a.year and b.year and not reprint else None
    short = len(" ".join(toks(a.title))) < 25
    if au == "clash":
        return "review", s, f"author clash {sorted(sa)[:2]} vs {sorted(sb)[:2]}"
    if s >= 0.93 and au == "match" and (dy is None or dy <= AUTO_YEARS) and not short:
        return "auto", s, f"title {s:.2f}, author, dy={dy}"
    if s >= 0.99 and au == "match" and dy is not None and dy <= FUZZY_YEARS:
        return "auto", s, f"short exact title, author, dy={dy}"
    if s >= 0.97 and au == "unknown" and dy is not None and dy <= 1 and not short:
        return "auto", s, f"title {s:.2f}, one side no authors, dy={dy}"
    return (
        "review",
        s,
        f"title {s:.2f}, author {au}, dy={dy}{', short title' if short else ''}",
    )


def fuzzy_score(a: Manif, b: Manif) -> tuple[float, float]:
    """Token-set Jaccard on the title words and the SequenceMatcher ratio (tie-break) of the folded titles."""
    ta, tb = set(toks(a.title)), set(toks(b.title))
    if not ta or not tb:
        return 0.0, 0.0
    j = len(ta & tb) / len(ta | tb)
    r = difflib.SequenceMatcher(
        None, " ".join(sorted(ta)), " ".join(sorted(tb))
    ).ratio()
    return j, r


def title_suffix(t: str) -> str:
    """The folded trailing segment after the last " - ", an em dash or ": " ('' when there is none or it is one word)."""
    parts = _SEP.split(t or "")
    seg = clean_title(parts[-1]) if len(parts) > 1 else ""
    return seg if len(seg.split()) >= 2 else ""


def series_suffixes(manifs: Iterable[Manif]) -> set[tuple[str, str]]:
    """(author surname, suffix) pairs where the same trailing title segment recurs on >= SERIES_MIN records of that author."""
    cnt: collections.Counter[tuple[str, str]] = collections.Counter()
    for m in manifs:
        suf = title_suffix(m.title)
        if suf:
            for s in surnames(m.au):
                cnt[(s, suf)] += 1
    return {k for k, n in cnt.items() if n >= SERIES_MIN}


def abstract_jaccard(a: Manif, b: Manif) -> float | None:
    """Token Jaccard of the two abstracts' content words; None unless both have a real abstract (>= 200 characters)."""
    if len(a.abstract) < 200 or len(b.abstract) < 200:
        return None
    wa = {w for w in clean_title(a.abstract).split() if len(w) > 3 and w not in STOP}
    wb = {w for w in clean_title(b.abstract).split() if len(w) > 3 and w not in STOP}
    return len(wa & wb) / len(wa | wb) if wa and wb else None


def fuzzy_pair(
    a: Manif, b: Manif, series: set[tuple[str, str]] | None = None
) -> tuple[bool, float, str]:
    """Pass 3: same author (a surname in common among the first three), year within 2, no guard, Jaccard >= 0.7. `series`
    (series_suffixes) vetoes a pair that shares a boilerplate suffix."""
    if not surnames(a.au) & surnames(b.au):
        return False, 0.0, ""
    if not (a.year and b.year) or abs(a.year - b.year) > FUZZY_YEARS:
        return False, 0.0, ""
    j, r = fuzzy_score(a, b)
    if j < FUZZY_JACCARD or r < FUZZY_RATIO:
        return False, j, ""
    if min(len(" ".join(toks(a.title))), len(" ".join(toks(b.title)))) < 25:
        return False, j, ""
    g = guard(a, b)
    if g:
        return False, j, g
    sa, sb = title_suffix(a.title), title_suffix(b.title)
    if (
        series
        and sa
        and sa == sb
        and any((s, sa) in series for s in surnames(a.au) & surnames(b.au))
    ):
        return False, j, "series suffix"
    why = f"fuzzy title jaccard {j:.2f} ratio {r:.2f}"
    aj = abstract_jaccard(a, b)
    if aj is not None and aj < ABSTRACT_DIFFER:
        return True, 0.5 * j, f"{why}; abstracts differ (jaccard {aj:.2f})"
    return True, j + 0.01 * r, why


# ----------------------------------------------------------------------------------------------- overrides
@dataclass
class Overrides:
    same: list[tuple[str, str, str]] = field(default_factory=list)
    differ: list[tuple[str, str, str]] = field(default_factory=list)
    role: dict[str, str] = field(default_factory=dict)


def parse_overrides(text: str) -> Overrides:
    """One decision per line: `same|differ A B [reason] # who date`, `role RID ROLE`. Other verbs (primary, field, link) are
    kept in the file for later steps and ignored here."""
    o = Overrides()
    for line in text.splitlines():
        body, _, _who = line.partition("#")
        w = body.split()
        if len(w) >= 3 and w[0] in ("same", "differ"):
            (o.same if w[0] == "same" else o.differ).append(
                (w[1], w[2], " ".join(w[3:]))
            )
        elif len(w) == 3 and w[0] == "role":
            o.role[w[1]] = w[2]
    return o


def load_overrides(path: Path) -> Overrides:
    return (
        parse_overrides(path.read_text(encoding="utf-8"))
        if path.exists()
        else Overrides()
    )


def append_override(
    path: Path, verb: str, a: str, b: str, reason: str = "", who: str = "human"
) -> str:
    line = (
        f"{verb:<6} {a} {b}   {reason}".rstrip()
        + f"   # {who} {datetime.date.today().isoformat()}\n"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a", encoding="utf-8") as f:
        f.write(line)
    return line.rstrip()


def _index(manifs: dict[str, Manif]) -> dict[str, set[str]]:
    """Every name a manifestation answers to (record id, cid, strong id curies) -> record ids."""
    ix: dict[str, set[str]] = collections.defaultdict(set)
    for m in manifs.values():
        ix[m.mid].add(m.mid)
        if m.cid:
            ix[m.cid].add(m.mid)
        for k in strong(m.ids):
            ix[k].add(m.mid)
    return ix


# ----------------------------------------------------------------------------------------------- clustering
class Clusters:
    """Union-find that refuses a merge joining two manifestations that a `differ` line separates."""

    def __init__(self, differ: set[frozenset[str]]) -> None:
        self.parent: dict[str, str] = {}
        self.members: dict[str, list[str]] = {}
        self.differ = differ
        self.cannot: dict[str, set[str]] = collections.defaultdict(set)
        for p in differ:
            a, b = tuple(p) if len(p) == 2 else (next(iter(p)),) * 2
            self.cannot[a].add(b)
            self.cannot[b].add(a)

    def find(self, x: str) -> str:
        self.parent.setdefault(x, x)
        self.members.setdefault(x, [x])
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def blocked(self, a: str, b: str) -> bool:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        small, big = sorted((ra, rb), key=lambda r: len(self.members[r]))
        bigset = set(self.members[big])
        return any(
            self.cannot[m] & bigset for m in self.members[small] if m in self.cannot
        )

    def union(self, a: str, b: str) -> bool:
        if self.blocked(a, b):
            return False
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return True
        keep, drop = min(ra, rb), max(ra, rb)
        self.parent[drop] = keep
        self.members[keep].extend(self.members.pop(drop))
        return True


def link(
    manifs: list[Manif],
    overrides: Overrides | None = None,
    fuzzy: bool = True,
    zlinks: list[tuple[str, str, str, str]] | None = None,
) -> Result:
    """Passes 0-3 over `manifs` (pass 0 is make_manif). Deterministic: same input, same Result."""
    ov = overrides or Overrides()
    ms = {m.mid: m for m in sorted(manifs, key=lambda m: m.mid)}
    ix = _index(ms)
    differ: set[frozenset[str]] = set()
    for a, b, _ in ov.differ:
        for x in sorted(ix.get(a, ())):
            for y in sorted(ix.get(b, ())):
                differ.add(frozenset((x, y)))
    cl = Clusters(differ)
    for mid in ms:
        cl.find(mid)
    edges: list[Edge] = []
    queue: list[QueueRow] = []
    decided_pairs = {frozenset(p[:2]) for p in ov.same} | {
        frozenset(p[:2]) for p in ov.differ
    }

    def pub_dois(x: str) -> set[str]:
        return {
            d
            for m in cl.members[cl.find(x)]
            for d in _dois(ms[m])
            if not is_repo_doi(d)
        }

    def accept(a: str, b: str, tier: str, score: float, how: str) -> bool:
        if cl.find(a) == cl.find(b):
            return True
        if tier == "score":
            # a title match never joins two clusters that hold different publisher DOIs, also through a third record without
            # one: Gardner's monthly "Mathematical Games" columns all match the ccc card, yet are distinct works
            da, db = pub_dois(a), pub_dois(b)
            if da and db and not da & db:
                return False
        if cl.union(a, b):
            edges.append(Edge(a, b, tier, score, how))
            return True
        return False

    # overrides first: must-link
    for a, b, _why in ov.same:
        xs, ys = sorted(ix.get(a, ())), sorted(ix.get(b, ()))
        if xs and ys:
            accept(xs[0], ys[0], "override", 1.0, "override:same")
    # zenodo-links.tsv (principia/zenodo_links.py): concept/version DOIs and explicit related identifiers merge;
    # translation_of is a link only (a `translation` queue row), never a merge
    for kind, da, db, why in zlinks or []:
        xs, ys = sorted(ix.get(f"doi:{da}", ())), sorted(ix.get(f"doi:{db}", ()))
        if not xs or not ys:
            continue
        if kind in ("version", "identical"):
            for x in xs + ys:
                accept(xs[0], x, "strong", 1.0, f"zenodo:{kind}")
        elif kind == "translation_of" and cl.find(xs[0]) != cl.find(ys[0]):
            queue.append(
                QueueRow("translation", xs[0], ys[0], 1.0, f"translation_of ({why})")
            )
    # pass 1: strong ids
    byid: dict[str, list[str]] = collections.defaultdict(list)
    for m in ms.values():
        for k in strong(m.ids):
            byid[k].append(m.mid)
    for k in sorted(byid):
        v = byid[k]
        for x in v[1:]:
            accept(v[0], x, "strong", 1.0, f"strong:{k}")
    # id-conflict check: strong-id clusters whose titles disagree are flagged, not trusted
    groups: dict[str, list[Manif]] = collections.defaultdict(list)
    for mid, m in ms.items():
        groups[cl.find(mid)].append(m)
    for root in sorted(groups):
        g = groups[root]
        for o in g[1:]:
            base = g[0]
            if base.withheld or o.withheld:
                continue
            ta, tb = " ".join(toks(base.title)), " ".join(toks(o.title))
            if (
                not ta
                or not tb
                or (
                    min(len(ta), len(tb)) >= 8
                    and (ta.startswith(tb) or tb.startswith(ta))
                )
            ):
                continue
            if title_sim(base.title, o.title) < 0.5:
                queue.append(
                    QueueRow(
                        "conflict",
                        base.mid,
                        o.mid,
                        title_sim(base.title, o.title),
                        "strong-id cluster, titles disagree",
                    )
                )
                break
    # pass 2: blocking. A record is filed under its two rarest title tokens (document frequency <= 60) and is compared with
    # every record filed under any of its own rare tokens (a title that extends another, "Old and new problems ...: van der
    # Waerden's theorem", has rarer words of its own), and with every record of the same normalised title (a title of common
    # words only, "A stopping time problem on the positive integers", has no rare token once the index grows).
    df = collections.Counter(w for m in ms.values() for w in set(toks(m.title)))
    blocks: dict[str, set[str]] = collections.defaultdict(set)
    rare: dict[str, set[str]] = {}
    for m in ms.values():
        if id_only(m):
            continue  # theorem pages are webpages: they join works only by id or URL
        if toks(m.title):
            blocks["=" + " ".join(toks(m.title))].add(m.mid)
        rare[m.mid] = {w for w in toks(m.title) if df[w] <= 60}
        for w in sorted(set(toks(m.title)), key=lambda w: (df[w], w))[:2]:
            if df[w] <= 60:
                blocks[w].add(m.mid)
    pairs = {(x, y) for b in blocks.values() for x, y in _pairs(sorted(b))}
    for x, ws in rare.items():
        for w in ws:
            pairs |= {(min(x, y), max(x, y)) for y in blocks.get(w, ()) if y != x}
    cand = sorted(pairs)
    auto: list[tuple[str, str, float, str]] = []
    for x, y in cand:
        if cl.find(x) == cl.find(y) or frozenset((x, y)) in decided_pairs:
            continue
        d, s, why = pair_score(ms[x], ms[y])
        if d == "auto":
            auto.append((x, y, s, why))
        elif d == "review":
            queue.append(QueueRow("review", x, y, s, why))
    # a record whose title matches two records of different publisher DOIs (a ccc card "Mathematical Games", 1972, and two
    # 1972 columns of that name) cannot tell which one it is: it joins neither
    partners: dict[str, set[str]] = collections.defaultdict(set)
    for x, y, _s, _why in auto:
        partners[x].add(y)
        partners[y].add(x)
    ambiguous = set()
    for x, ps in partners.items():
        roots = {
            cl.find(p): p for p in sorted(ps)
        }  # partners an override or a strong id already joined count once
        ds = [d for d in (pub_dois(p) for p in roots.values()) if d]
        if any(not a & b for i, a in enumerate(ds) for b in ds[i + 1 :]):
            ambiguous.add(x)
    for x, y, s, why in sorted(auto, key=lambda r: (-r[2], r[0], r[1])):
        if x in ambiguous or y in ambiguous:
            queue.append(
                QueueRow(
                    "review",
                    x,
                    y,
                    s,
                    "ambiguous: the title matches works of different DOIs",
                )
            )
            continue
        if not accept(x, y, "score", s, f"score:{s:.2f}"):
            queue.append(
                QueueRow(
                    "review",
                    x,
                    y,
                    s,
                    "cannot-link (a differ line or different publisher DOIs) blocks the merge",
                )
            )
    # pass 3: fuzzy tier
    if fuzzy:
        series = series_suffixes(ms.values())
        fz: list[tuple[str, str, float, str]] = []
        sblock: dict[str, list[str]] = collections.defaultdict(list)
        for m in ms.values():
            if id_only(m) or m.withheld or not m.year:
                continue
            for s in surnames(m.au):
                sblock[s].append(m.mid)
        seen: set[tuple[str, str]] = set()
        for s in sorted(sblock):
            for x, y in _pairs(sorted(sblock[s])):
                if (
                    (x, y) in seen
                    or cl.find(x) == cl.find(y)
                    or frozenset((x, y)) in decided_pairs
                ):
                    continue
                seen.add((x, y))
                ok, sc, why = fuzzy_pair(ms[x], ms[y], series)
                if ok:
                    fz.append((x, y, sc, why))
        for x, y, sc, why in sorted(fz, key=lambda r: (-r[2], r[0], r[1])):
            if cl.find(x) == cl.find(y):
                continue
            # queue only: a fuzzy pair becomes one work through a `same` override, never by itself
            queue.append(
                QueueRow(
                    "review" if "abstracts differ" in why else "fuzzy", x, y, sc, why
                )
            )
    queue = [q for q in queue if frozenset((q.a, q.b)) not in decided_pairs]
    queue.sort(key=lambda q: (q.kind, -q.score, q.a, q.b))
    roles = {mid: ov.role.get(mid) or role_of(m) for mid, m in ms.items()}
    return Result(ms, {mid: cl.find(mid) for mid in ms}, edges, queue, roles)


def _pairs(v: list[str]) -> Iterator[tuple[str, str]]:
    for i in range(len(v)):
        for j in range(i + 1, len(v)):
            yield v[i], v[j]


def role_of(m: Manif) -> str:
    if "reprint" in m.flags:
        return "reprint"
    if m.src == "ccc":
        return "card"
    if m.src == "missing":
        return "stub"
    if m.src == "fringe":
        return "fringe"  # metadata-only neighbour: a core copy (even a ccc card) heads the work (#260)
    if m.src == "pa":
        return "webpage"
    if m.src == "oam" or m.sub == "preprint":
        return "preprint"
    return "vor"


# ----------------------------------------------------------------------------------------------- ledger
HEADER = "# work\trid\trole\thow\tdecided\tat"
TIER_ORDER = {"strong": 0, "override": 0, "score": 1, "fuzzy": 2}


@dataclass
class Row:
    work: str
    rid: str
    role: str
    how: str
    decided: str
    at: str


def read_ledger(path: Path) -> list[Row]:
    if not path.exists():
        return []
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        c = line.split("\t")
        if len(c) == 6:
            rows.append(Row(*c))
    return rows


def read_redirects(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            c = line.split("\t")
            if len(c) >= 2 and not line.startswith("#"):
                out[c[0]] = c[1]
    return out


def resolve(work: str, redirects: dict[str, str]) -> str:
    """Follow merged-into redirects (old ids never die)."""
    seen = set()
    while work in redirects and work not in seen:
        seen.add(work)
        work = redirects[work]
    return work


def mint(founder: str, taken: set[str]) -> str:
    h = hashlib.sha1(founder.encode()).hexdigest()
    n = 7
    while True:
        w = "work:" + _b32(h, n)
        if w not in taken:
            return w
        n += 1


def _b32(hexd: str, n: int) -> str:
    alphabet = "0123456789abcdefghjkmnpqrstvwxyz"
    x = int(hexd, 16)
    out = ""
    for _ in range(max(n, 7)):
        out += alphabet[x % 32]
        x //= 32
    return out[:n]


def assign(
    res: Result, old: list[Row], old_redirects: dict[str, str], today: str
) -> tuple[list[Row], dict[str, str]]:
    """Ledger rows for a Result. Work ids are minted once: a cluster keeps the id its members already hold in `old` (the
    id covering most of them); when several old works merge, the biggest keeps its id and the others redirect to it; a split
    leaves the old id with the biggest part and mints for the rest (id = hash of the new cluster's smallest record id)."""
    old_of = {r.rid: resolve(r.work, old_redirects) for r in old}
    old_at = {r.rid: r.at for r in old}
    old_size = collections.Counter(old_of.values())
    by_root: dict[str, list[str]] = collections.defaultdict(list)
    for mid, root in res.cluster.items():
        by_root[root].append(mid)
    redirects = dict(old_redirects)
    claimed: dict[str, str] = {}  # old work id -> root that keeps it
    # biggest overlap first (then smallest root) decides who keeps an old id
    contest = []
    for root, mids in by_root.items():
        cnt = collections.Counter(old_of[m] for m in mids if m in old_of)
        for w, n in cnt.items():
            contest.append((-n, -old_size[w], root, w))
    for _n, _s, root, w in sorted(contest):
        if w not in claimed and root not in claimed.values():
            claimed[w] = root
    work_of: dict[str, str] = {}
    for w, root in claimed.items():
        work_of[root] = w
    taken = set(claimed) | set(redirects) | set(old_of.values())
    for root in sorted(by_root):
        if root not in work_of:
            work_of[root] = mint(root, taken)
            taken.add(work_of[root])
    # old works that merged into a surviving one redirect to it
    for root, mids in by_root.items():
        for w in {old_of[m] for m in mids if m in old_of}:
            if w != work_of[root] and claimed.get(w) != root:
                redirects[w] = work_of[root]
    for w in list(
        redirects
    ):  # a redirect to an id that is itself live again would loop: live ids win
        if w in set(work_of.values()):
            del redirects[w]
    # how: walk the accepted edges from the smallest member
    adj: dict[str, list[Edge]] = collections.defaultdict(list)
    for e in res.edges:
        adj[e.a].append(e)
        adj[e.b].append(e)
    rows: list[Row] = []
    for root, mids in sorted(by_root.items()):
        how = {root: ("founder", "auto")}
        todo = [root]
        while todo:
            cur = todo.pop(0)
            for e in sorted(adj[cur], key=lambda e: (TIER_ORDER[e.tier], e.a, e.b)):
                nxt = e.b if e.a == cur else e.a
                if nxt not in how and cl_member(res, nxt, root):
                    dec = (
                        "human"
                        if e.tier == "override"
                        else "weak"
                        if e.tier == "fuzzy"
                        else "auto"
                    )
                    how[nxt] = (e.how, dec)
                    todo.append(nxt)
        for mid in sorted(mids):
            h, d = how.get(mid, ("founder", "auto"))
            rows.append(
                Row(work_of[root], mid, res.roles[mid], h, d, old_at.get(mid, today))
            )
    rows.sort(key=lambda r: (r.work, r.rid))
    return rows, redirects


def cl_member(res: Result, mid: str, root: str) -> bool:
    return res.cluster.get(mid) == root


def write_ledger(path: Path, rows: list[Row]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    out = [HEADER] + [
        "\t".join((r.work, r.rid, r.role, r.how, r.decided, r.at)) for r in rows
    ]
    path.write_text("\n".join(out) + "\n", encoding="utf-8")


def write_redirects(path: Path, redirects: dict[str, str]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    out = ["# old\tnew"] + [f"{a}\t{b}" for a, b in sorted(redirects.items())]
    path.write_text("\n".join(out) + "\n", encoding="utf-8")


def write_queue(path: Path, res: Result, titles: dict[str, str] | None = None) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    out = ["# kind\tscore\ta\tb\ttitle_a\ttitle_b\twhy"]
    for q in res.queue:
        ta, tb = res.manifs[q.a].title[:80], res.manifs[q.b].title[:80]
        out.append("\t".join((q.kind, f"{q.score:.3f}", q.a, q.b, ta, tb, q.why)))
    path.write_text("\n".join(out) + "\n", encoding="utf-8")


# ----------------------------------------------------------------------------------------------- driver and CLI
def lit_dir() -> Path:
    return paths.ROOT / "work" / "lit"


# ----------------------------------------------------------------------------------------------- membership (search side)
ROLE_RANK = {
    "vor": 0,
    "preprint": 1,
    "reprint": 2,
    "card": 3,
    "fringe": 4,
    "stub": 5,  # cited, not held: heads only a work with no held copy
    "webpage": 6,
}  # which copy heads a work's hit


def ledger_path() -> Path:
    """The ledger file: this checkout's own, else the data root's (a sparse worktree may lack work/lit)."""
    own = lit_dir() / "works.tsv"
    if own.exists():
        return own
    return paths.data_root() / "work" / "lit" / "works.tsv"


class Membership:
    """rid -> work (and role) from the ledger, read once. Search collapses hits on `work_of`; `members` lists a work's
    copies. An empty Membership (no ledger) collapses nothing, so callers fall back to the index's own grouping."""

    def __init__(self, rows: Iterable[Row] = ()) -> None:
        self.work: dict[str, str] = {}
        self.role: dict[str, str] = {}
        self.members: dict[str, list[str]] = {}
        for r in rows:
            self.work[r.rid] = r.work
            self.role[r.rid] = r.role
            self.members.setdefault(r.work, []).append(r.rid)

    def __bool__(self) -> bool:
        return bool(self.work)

    def work_of(self, rid: str) -> str | None:
        return self.work.get(rid)

    def rank(self, rid: str) -> int:
        """Display preference of a copy (lower heads the work): vor, preprint, reprint, card, fringe, stub, webpage."""
        return ROLE_RANK.get(self.role.get(rid, ""), 7)

    def siblings(self, rid: str) -> list[str]:
        w = self.work.get(rid)
        return [m for m in self.members.get(w or "", []) if m != rid]


_MEMBERS: dict[str, tuple[int, Membership]] = {}


def membership(path: Path | str | None = None) -> Membership:
    """The ledger as a Membership, cached per file and mtime. Missing file: an empty Membership."""
    p = Path(path) if path else ledger_path()
    try:
        mt = p.stat().st_mtime_ns
    except OSError:
        return Membership()
    hit = _MEMBERS.get(str(p))
    if hit and hit[0] == mt:
        return hit[1]
    m = Membership(read_ledger(p))
    _MEMBERS[str(p)] = (mt, m)
    return m


def build(
    manifs: list[Manif],
    lit: Path,
    fuzzy: bool = True,
    write: bool = True,
    today: str | None = None,
) -> tuple[Result, list[Row]]:
    today = today or datetime.date.today().isoformat()
    from principia import zenodo_links

    res = link(
        manifs,
        load_overrides(lit / "works-overrides.txt"),
        fuzzy=fuzzy,
        zlinks=zenodo_links.read_links(lit / "zenodo-links.tsv"),
    )
    rows, redirects = assign(
        res,
        read_ledger(lit / "works.tsv"),
        read_redirects(lit / "works-redirects.tsv"),
        today,
    )
    if write:
        write_ledger(lit / "works.tsv", rows)
        write_redirects(lit / "works-redirects.tsv", redirects)
        write_queue(lit / "works-queue.tsv", res)
    return res, rows


def summary(res: Result, rows: list[Row]) -> dict:
    by_work: dict[str, list[Row]] = collections.defaultdict(list)
    for r in rows:
        by_work[r.work].append(r)
    tier = collections.Counter()
    for g in by_work.values():
        if len(g) == 1:
            tier["single"] += 1
        elif any(r.decided == "weak" for r in g):
            tier["fuzzy"] += 1
        elif any(r.how.startswith("score") for r in g):
            tier["scored"] += 1
        elif any(r.how.startswith("override") for r in g):
            tier["override"] += 1
        else:
            tier["strong"] += 1
    return {
        "manifestations": len(rows),
        "works": len(by_work),
        "clusters_by_tier": dict(tier),
        "queue": dict(collections.Counter(q.kind for q in res.queue)),
    }


def _find_rows(
    rows: list[Row],
    key: str,
    redirects: dict[str, str],
    res_ix: dict[str, set[str]] | None = None,
) -> list[Row]:
    key = resolve(key, redirects)
    hit = [r for r in rows if r.work == key]
    if hit:
        return hit
    mine = {r.rid for r in rows if r.rid == key}
    if not mine and res_ix:
        mine = res_ix.get(key, set())
    w = {r.work for r in rows if r.rid in mine}
    return [r for r in rows if r.work in w]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="principia lit works",
        description="works ledger: build, show, why, merge, split, queue",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser(
        "build",
        help="link the unified index's records into works (dry run unless --write)",
    )
    b.add_argument(
        "--write",
        action="store_true",
        help="write work/lit/works.tsv, works-redirects.tsv and works-queue.tsv",
    )
    b.add_argument(
        "--no-fuzzy", action="store_true", help="skip the weak fuzzy title tier"
    )
    b.add_argument(
        "--samples",
        type=int,
        default=0,
        metavar="N",
        help="print N sample fuzzy pairs (title A | title B | score)",
    )
    for name in ("show", "why"):
        p = sub.add_parser(
            name,
            help={"show": "a work's members", "why": "the how chain for each member"}[
                name
            ],
        )
        p.add_argument(
            "id", help="work:id, record id, cid or strong id (doi:..., arxiv:...)"
        )
    for name, hlp in (
        ("merge", "must-link two records/works (writes works-overrides.txt)"),
        ("split", "cannot-link two (differ)"),
    ):
        p = sub.add_parser(name, help=hlp)
        p.add_argument("a")
        p.add_argument("b")
        p.add_argument("reason", nargs="*")
    z = sub.add_parser(
        "zenodo",
        help="ask the Zenodo API for concept/version DOIs and translation twins among the index's Zenodo records",
    )
    z.add_argument(
        "--write",
        action="store_true",
        help="write work/lit/zenodo-links.tsv (else a dry run)",
    )
    q = sub.add_parser("queue", help="the review queue")
    q.add_argument("--kind", choices=["review", "fuzzy", "conflict", "translation"])
    q.add_argument("--n", type=int, default=20)
    a = ap.parse_args(argv)
    lit = lit_dir()
    ledger = lit / "works.tsv"
    if a.cmd == "build":
        res, rows = build(
            load_db(paths.data_path("unified_db")),
            lit,
            fuzzy=not a.no_fuzzy,
            write=a.write,
        )
        print(json.dumps(summary(res, rows)))
        for q_ in [q for q in res.queue if q.kind == "fuzzy"][: a.samples]:
            print(
                f"{res.manifs[q_.a].title[:70]} | {res.manifs[q_.b].title[:70]} | {q_.score:.2f}"
            )
        if not a.write:
            print("dry run; --write to update work/lit/works.tsv", file=sys.stderr)
        return 0
    if a.cmd == "zenodo":
        from principia import zenodo_links as zl

        dois: set[str] = set()
        for m in load_db(paths.data_path("unified_db")):
            dois |= {d.lower() for d in m.ids.get("doi", []) if zl.zenodo_id(d)}
        recs = zl.fetch_all([i for i in map(zl.zenodo_id, dois) if i])
        idx = (
            paths.ROOT / "work" / "library" / "INDEX.md"
        )  # DOIs the library holds count as known too
        lib = (
            {
                d.lower()
                for d in re.findall(
                    r"10\.5281/zenodo\.\d+", idx.read_text(encoding="utf-8")
                )
            }
            if idx.exists()
            else set()
        )
        links = zl.derive(recs, dois | lib)
        kinds = collections.Counter(x[0] for x in links)
        print(
            json.dumps(
                {"zenodo_dois": len(dois), "records": len(recs), "links": dict(kinds)}
            )
        )
        if a.write:
            zl.write_links(lit / "zenodo-links.tsv", links)
        else:
            print(
                "dry run; --write to update work/lit/zenodo-links.tsv", file=sys.stderr
            )
        return 0
    if a.cmd in ("merge", "split"):
        line = append_override(
            lit / "works-overrides.txt",
            "same" if a.cmd == "merge" else "differ",
            a.a,
            a.b,
            " ".join(a.reason),
        )
        print(line)
        print("takes effect at the next `./p lit works build --write`", file=sys.stderr)
        return 0
    rows = read_ledger(ledger)
    redirects = read_redirects(lit / "works-redirects.tsv")
    if a.cmd == "queue":
        qf = lit / "works-queue.tsv"
        lines = (
            [x for x in qf.read_text(encoding="utf-8").splitlines()[1:] if x]
            if qf.exists()
            else []
        )
        lines = [x for x in lines if not a.kind or x.startswith(a.kind + "\t")]
        print("\n".join(lines[: a.n]) or "queue empty")
        return 0
    got = _find_rows(rows, a.id, redirects)
    if not got:
        print(
            f"no work for {a.id!r} (run `./p lit works build --write` first?)",
            file=sys.stderr,
        )
        return 1
    print(
        got[0].work
        + (f"   (redirect from {a.id})" if resolve(a.id, redirects) != a.id else "")
    )
    for r in got:
        print(
            f"  {r.rid:<40} {r.role:<9} "
            + (f"{r.how}  [{r.decided} {r.at}]" if a.cmd == "why" else "")
        )
    return 0
