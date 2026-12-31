"""webindex: the public snapshot as a read-optimised SQLite for the static search page (site/), read over HTTP ranges.

  ./p lit index --export-web OUTDIR [--from-snapshot FILE]

OUTDIR/unified_public.sqlite  one file, VACUUMed, FTS5 optimised, rowids grouped by class then rank (so a class filter is a
                              rowid range and good hits share pages)
OUTDIR/bootstrap.json         what the page prefetches: classes, counts, newest and top records, and the page runs of the
                              B-tree interior pages / FTS segment index (so later lookups cost one read each), and
                              `btrees`: which table or index owns which pages (Analyze in the page's stats for nerds)

The input is the public snapshot file (unified_export.export, policy-scanned again here) and nothing else: a column can only
hold what the snapshot holds. Same snapshot (and manifest) -> same bytes. Schema notes: site/README.md.
"""

from __future__ import annotations

import datetime
import gzip
import hashlib
import json
import math
import os
import re
import sqlite3
import tempfile
import struct
import time
import urllib.parse
from collections.abc import Callable
from collections.abc import Set as AbstractSet
from pathlib import Path
from typing import Any

from principia import ontopic, publish_config, unified, unified_export as X
from principia.litkit import textfold

DB_NAME = "unified_public.sqlite"
BOOTSTRAP = "bootstrap.json"
PAGE_SIZE = 8192  # measured: a quarter of the first-load requests of 4096, less per query than 16384
# (key, label, on by default). Order = rowid order in the file.
CLASSES: tuple[tuple[str, str, bool], ...] = (
    ("papers", "Papers", True),
    ("notes", "Project notes", False),  # off by default (user, 24 Dec): papers first
    ("conjectures", "Formal conjectures", False),
    ("atlas", "Atlas of conditions", False),
    ("statements", "Other statements", False),
    ("lean", "Lean declarations", False),
    ("project", "Parts, memos, repo files", False),
)
CLS = {k: i for i, (k, _, _) in enumerate(CLASSES)}
RELATED_SOURCE_MAX = (
    60  # a record citing more than this many is a list, not a co-citation signal
)
RELATED_KEEP = 8
SHOWN_IDS = ("doi", "arxiv", "openalex", "zenodo")
ALIAS_IDS = ("doi", "arxiv", "openalex", "zenodo", "isbn", "oeis")
NEWEST_N = 30
TOP_NOTES_N = 8
TOP_N = 20
SNIP = 160
WEB_SCHEMA = "5"  # bump when a table or column changes (site/llms.txt documents the schema)
# 4: fts column `sur` (author surnames), tables `author` and `facet`, rank tiers in the bootstrap (backlog #563, #564)
# 5: card column `has_lean` (Lean attached via Zenodo, GitHub or arXiv; #558), also lean code 1 in the facet blob
BUILDER = f"principia.webindex {WEB_SCHEMA}"
SCHEMA_DOC = publish_config.pages_url() + "/llms.txt"
REPO = publish_config.repo_url()  # principia/publish_config.py
NOTE_URL = "https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note="
STACKS_BLOB = "https://github.com/AxiomMath/Stacks/blob/main/"
ID_URL = {
    "doi": "https://doi.org/",
    "arxiv": "https://arxiv.org/abs/",
    "openalex": "https://openalex.org/",
}
# CURIE prefix -> page for a link target that is not a record ("Links outside the index"). Parts have no address that
# follows from their id (their Principia link is the chat thread, named by title), so they stay plain text.
TARGET_URL = {
    **ID_URL,
    "oa": "https://openalex.org/",
    "zenodo": "https://zenodo.org/records/",
    "oeis": "https://oeis.org/",
    "stacks": "https://stacks.math.columbia.edu/tag/",
    "github": "https://github.com/",
    "gh": "https://github.com/",
    "isbn": "https://openlibrary.org/isbn/",
}
# the local build's spellings of external ids (unified_export.public_target): oa:ax:<arXiv id>, oa:doi:<DOI>, oa:W…
TARGET_ALIAS = {"oa:ax:": "arxiv:", "oa:doi:": "doi:"}
NOTE_TARGET = re.compile(r"principia:(?:note:)?(n-[0-9a-f]{6,})")
_CITE = re.compile(r"^(?P<au>.*?)\s*\((?P<year>\d{4})\)\s*(?P<rest>.+)$", re.S)

SCHEMA = """
CREATE TABLE meta(k TEXT PRIMARY KEY, v TEXT) WITHOUT ROWID;
CREATE TABLE card(rid INTEGER PRIMARY KEY, cls INTEGER NOT NULL, source TEXT, kind TEXT, subkind TEXT,
  trust TEXT, status TEXT, title TEXT, who TEXT, date TEXT, url TEXT, flags TEXT, pr REAL, snip TEXT,
  adate TEXT, almanac_ok INTEGER NOT NULL, has_lean INTEGER NOT NULL);
CREATE TABLE detail(rid INTEGER PRIMARY KEY, cid TEXT, body TEXT, authors TEXT, ids TEXT, tags TEXT, extra TEXT,
  external TEXT, signals TEXT, fields TEXT);
CREATE TABLE ids(value TEXT NOT NULL, scheme TEXT NOT NULL, rid INTEGER NOT NULL, PRIMARY KEY(value, scheme, rid))
  WITHOUT ROWID;
CREATE TABLE outl(rid INTEGER NOT NULL, rel TEXT NOT NULL, other INTEGER NOT NULL, PRIMARY KEY(rid, rel, other))
  WITHOUT ROWID;
CREATE TABLE inl(rid INTEGER NOT NULL, rel TEXT NOT NULL, other INTEGER NOT NULL, PRIMARY KEY(rid, rel, other))
  WITHOUT ROWID;
CREATE TABLE related(rid INTEGER NOT NULL, n INTEGER NOT NULL, other INTEGER NOT NULL, w REAL NOT NULL,
  via INTEGER NOT NULL, ex INTEGER NOT NULL, PRIMARY KEY(rid, n)) WITHOUT ROWID;
CREATE VIRTUAL TABLE fts USING fts5(title, names, body, sur, content='',
  tokenize='porter unicode61 remove_diacritics 2');
CREATE TABLE author(surname_norm TEXT NOT NULL, display TEXT NOT NULL, n INTEGER NOT NULL,
  PRIMARY KEY(surname_norm, display)) WITHOUT ROWID;
CREATE TABLE facet(part INTEGER PRIMARY KEY, data BLOB NOT NULL);
"""
INDEXES = """
CREATE INDEX card_new ON card(cls, date);
CREATE INDEX card_date ON card(date);
CREATE INDEX card_almanac ON card(adate, almanac_ok);
CREATE INDEX card_almanac_cls ON card(cls, almanac_ok, adate);
"""


def classify(r: dict[str, Any]) -> int:
    """The record's class (index into CLASSES); the order of the checks decides overlaps (an fc record is a conjecture
    even though it is formal)."""
    src, kind, sub = r["source"], r.get("kind"), r.get("subkind")
    if src == "notes":
        return CLS["notes"]
    if src == "fc":
        return CLS["conjectures"]
    if src == "atlas":
        return CLS["atlas"]
    if kind == "formal" or sub == "lean-file":
        return CLS["lean"]
    if src in ("parts", "work") or (src == "github" and sub != "preprint"):
        return CLS["project"]  # a paper PDF committed to a repo is a preprint (ghdocs.paper_meta, #562): Papers
    if kind == "work":
        return CLS["papers"]
    return CLS["statements"]


def has_lean(r: dict[str, Any]) -> int:
    """1 when the work comes with Lean files (the snapshot's extra.has_lean: Zenodo, GitHub or arXiv; #558)."""
    return int(bool((r.get("extra") or {}).get("has_lean")))


def _sig(r: dict[str, Any], key: str) -> float:
    """A numeric signal of the record (0.0 when absent or not a number; a bool is not a number here)."""
    v = (r.get("signals") or {}).get(key)
    return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else 0.0


# Rank tiers (backlog #564): inside a class, rowids run normal records, then demoted ones (AI-written text), then copies
# (a web page whose site already has a page of that title). The page multiplies bm25 by the tier's factor, read from the
# bootstrap's rowid ranges, so ranking never reads a row. The best-cited normal records (top BOOST_SHARE by PageRank) get
# a small boost the same way.
TIER_NORMAL, TIER_DEMOTED, TIER_COPY = 0, 1, 2
TIER_FACTOR = {TIER_NORMAL: 1.0, TIER_DEMOTED: 0.5, TIER_COPY: 0.25}
BOOST_FACTOR = 1.3
BOOST_SHARE = 0.05
WEB_SUBKINDS = ("webpage", "repo-doc")


def _title_key(r: dict[str, Any]) -> str:
    return " ".join(textfold.spaced(str(r.get("title") or "")).split())


def copy_ids(records: list[dict[str, Any]]) -> set[str]:
    """Ids of web pages whose site (source) has another page with the same folded title: all but the best-cited one."""
    groups: dict[tuple[str, str], list[dict[str, Any]]] = {}
    for r in records:
        key = _title_key(r)
        if r.get("subkind") in WEB_SUBKINDS and key:
            groups.setdefault((r["source"], key), []).append(r)
    out: set[str] = set()
    for rs in groups.values():
        rs.sort(key=lambda r: (-_sig(r, "pagerank"), -_sig(r, "cited_by_count"), r["id"]))
        out.update(r["id"] for r in rs[1:])
    return out


def tier_of(r: dict[str, Any], copies: AbstractSet[str] = frozenset()) -> int:
    if r["id"] in copies:
        return TIER_COPY
    if r.get("trust") == "ai-written":
        return TIER_DEMOTED
    return TIER_NORMAL


# rowid order of the file: class, then tier, then best-cited first; the id makes it total (same snapshot, same bytes)
def _rank_key(
    r: dict[str, Any], copies: AbstractSet[str] = frozenset()
) -> tuple[int, int, float, float, float, str]:
    return (
        classify(r),
        tier_of(r, copies),
        -_sig(r, "pagerank"),
        -_sig(r, "cited_by_count"),
        -float(r.get("quality") or 0),
        r["id"],
    )


def public_url(r: dict[str, Any]) -> str:
    """The record's own address, else one built from what the snapshot holds: a repo path in the public repo, a note on
    Principia, a Stacks Lean declaration on GitHub, or the DOI / arXiv / OpenAlex page."""
    url = str(r.get("url") or "")
    if url.startswith(("http://", "https://")):
        return url
    if url and r["source"] == "work":
        return f"{REPO}/blob/main/{url}"
    ids = r.get("ids") or {}
    if r["source"] == "notes":
        nid = (ids.get("principia") or [str(r.get("cid") or r["id"]).rsplit(":", 1)[-1]])[0]
        return NOTE_URL + nid if re.fullmatch(r"n-[0-9a-f]{6,}", nid) else ""
    ex = r.get("extra") or {}
    if (
        r["source"] == "stacks"
        and ex.get("repo") == "AxiomMath/Stacks"
        and ex.get("module")
        and ex.get("core_or_frontier") in ("Core", "Frontier")
    ):
        path = str(ex["module"]).replace(".", "/")
        line = f"#L{ex['line']}" if ex.get("line") else ""
        return f"{STACKS_BLOB}Stacks{ex['core_or_frontier']}/{path}.lean{line}"
    for scheme, base in ID_URL.items():
        if ids.get(scheme):
            return base + str(ids[scheme][0])
    return ""


def target_url(target: str) -> str:
    """The page of a link target outside the index, or "" when none follows from the CURIE alone."""
    t = target.strip()
    if t.startswith(("http://", "https://")):
        return t
    m = NOTE_TARGET.fullmatch(t)
    if m:
        return NOTE_URL + m.group(1)
    for alias, canon in TARGET_ALIAS.items():
        if t.lower().startswith(alias):
            t = canon + t[len(alias) :]
    scheme, sep, value = t.partition(":")
    base = TARGET_URL.get(scheme.lower()) if sep else None
    if (
        not base
        or not value
        or any(c.isspace() for c in value)
        or (":" in value and scheme.lower() != "doi")
    ):
        return ""
    if scheme.lower() in ("github", "gh") and value.count("/") < 1:
        return ""
    return base + urllib.parse.quote(value, safe="/:@-._~")


def view(r: dict[str, Any]) -> dict[str, Any]:
    """The record as the page shows it: a corpus paper's citation-style title split into authors, title and venue (the
    snapshot folds them together), a derived link, and a note's lead as its only text."""
    v = dict(r)
    v["url"] = public_url(r)
    m = _CITE.match(r.get("title") or "")
    if r["source"] == "corpus" and not r.get("authors") and m and m.group("au"):
        rest = m.group("rest").strip()
        title, _, venue = rest.rpartition(". ") if ". " in rest else (rest, "", "")
        v["authors"] = [a.strip() for a in m.group("au").split(", ") if a.strip()]
        v["title"] = title.rstrip(". ") or rest
        if venue:
            v["extra"] = {**(r.get("extra") or {}), "venue": venue.rstrip(". ")}
    if r["source"] == "notes":
        v["text"] = r.get("lead") or ""
    return v


def who(authors: list[str]) -> str:
    return ", ".join(authors[:3]) + (" et al." if len(authors) > 3 else "")


def surname(name: str) -> str:
    """The folded surname of an author as written ("Riho Terras", "Dan Lévy" -> terras, levy): its last word, letters and
    digits only. site/query.js surnameKey folds a typed word the same way."""
    words = re.sub(r"\s+et al\.?$", "", str(name)).split()
    return re.sub(r"[^a-z0-9]", "", textfold.fold(words[-1])) if words else ""


def author_rows(
    records: list[dict[str, Any]], min_n: int = 2
) -> list[tuple[str, str, int]]:
    """The author suggestion table (backlog #564): (surname, name as written, papers) for every name in the papers class
    whose surname has at least `min_n` papers. A surname that is mostly a title word (collatz, ...) is left out: it
    appears in more than AUTHOR_TITLE_RATIO times as many paper titles as it has papers, so suggesting it would be noise."""
    by_name: dict[tuple[str, str], set[int]] = {}
    title_df: dict[str, int] = {}
    for i, r in enumerate(records):
        if classify(r) != CLS["papers"]:
            continue
        for w in set(re.findall(r"[a-z0-9]+", textfold.fold(str(r.get("title") or "")))):
            title_df[w] = title_df.get(w, 0) + 1
        for a in r.get("authors") or []:
            sn = surname(str(a))
            if len(sn) > 1:
                by_name.setdefault((sn, " ".join(str(a).split())), set()).add(i)
    papers: dict[str, set[int]] = {}
    for (sn, _), ids in by_name.items():
        papers.setdefault(sn, set()).update(ids)
    keep = {
        sn
        for sn, ids in papers.items()
        if len(ids) >= min_n and title_df.get(sn, 0) <= AUTHOR_TITLE_RATIO * len(ids)
    }
    return sorted((sn, name, len(ids)) for (sn, name), ids in by_name.items() if sn in keep)


AUTHOR_TITLE_RATIO = 10


def flags_of(r: dict[str, Any]) -> str:
    s = r.get("signals") or {}
    out: list[str] = []
    if s.get("claims_full_proof"):
        out.append("claims a full proof")
    for f in s.get("red_flags") or []:
        text = str(f).replace("_", " ")
        if not ("full proof" in text and out):
            out.append(text)
    for k in ("retracted", "erratum"):
        if s.get(k) and k not in out:
            out.append(k)
    return "; ".join(out)


def names_column(r: dict[str, Any]) -> str:
    """Words a person searches by that are not the title: authors, the Lean name split up, ids, tags, key terms."""
    ex = r.get("extra") or {}
    parts = [str(a) for a in r.get("authors") or []]
    lean = ex.get("lean_name")
    if lean:
        parts += [str(lean), unified.lean_words(str(lean))]
    if r.get("kind") == "formal":
        parts.append(unified.lean_words(r.get("title") or ""))
    for scheme, vals in sorted((r.get("ids") or {}).items()):
        if scheme in ("doi", "arxiv", "stacks", "oeis"):
            parts += [str(v) for v in vals]
    parts += [str(t) for t in r.get("tags") or []]
    parts += [str(t) for t in ex.get("key_terms") or []]
    if ex.get("venue"):
        parts.append(str(ex["venue"]))
    return " ".join(parts)


def _links(
    records: list[dict[str, Any]],
) -> tuple[list[tuple[int, str, int]], list[list[list[str]]]]:
    """(resolved edges (rid, rel, other), per record the links whose target is not a record)."""
    by_cid: dict[str, int] = {}
    for rid, r in enumerate(records, 1):
        by_cid.setdefault(r.get("cid") or r["id"], rid)
        by_cid.setdefault(r["id"], rid)
        for a in _aliases(r):
            by_cid.setdefault(a, rid)
    for rid, r in enumerate(
        records, 1
    ):  # then the other names: a note cites a DOI, the record's cid is its OpenAlex id
        for scheme in ALIAS_IDS:
            for v in (r.get("ids") or {}).get(scheme) or []:
                by_cid.setdefault(f"{scheme}:{v}", rid)
    edges: set[tuple[int, str, int]] = set()
    external: list[list[list[str]]] = []
    for rid, r in enumerate(records, 1):
        ext: list[list[str]] = []
        for link in r.get("links") or []:
            other = by_cid.get(link["target"])
            if other is None:
                ext.append(
                    [link["rel"], link["target"], target_url(str(link["target"]))]
                )
            elif other != rid:
                edges.add((rid, link["rel"], other))
        external.append(ext)
    return sorted(edges), external


def almanac_date(r: dict[str, Any]) -> str | None:
    """The day the Almanac lists a record under: its own date when it names a day, else (a corpus paper, whose date is
    a year) the day it entered the index, if that paper is from that year or the one before."""
    date = str(r.get("date") or "")
    if len(date) >= 10:
        return date[:10]
    seen = str((r.get("extra") or {}).get("first_seen") or "")[:10]
    if len(seen) == 10 and date[:4].isdigit() and int(date[:4]) >= int(seen[:4]) - 1:
        return seen
    return None


def _on_topic(r: dict[str, Any]) -> bool:
    ex = r.get("extra") or {}
    words = [r.get("title"), r.get("text"), *(r.get("tags") or [])]
    words += ex.get("key_terms") or []
    return ontopic.on_topic_text(" ".join(str(w) for w in words if w))


def almanac_ok(
    records: list[dict[str, Any]], edges: list[tuple[int, str, int]]
) -> list[bool]:
    """Per record, whether the Almanac shows it by default. A paper is shown when it names a Collatz-type term, or cites
    or is cited by a paper that does, or a project note cites or mentions it. Other categories are never hidden here."""
    cls = [classify(r) for r in records]
    topic = [c == CLS["papers"] and _on_topic(r) for c, r in zip(cls, records)]
    ok = [c != CLS["papers"] or t for c, t in zip(cls, topic)]
    for src, _rel, dst in edges:
        for a, b in ((src - 1, dst - 1), (dst - 1, src - 1)):
            if topic[b] or cls[b] == CLS["notes"]:
                ok[a] = True
    return ok


def related_rows(
    edges: list[tuple[int, str, int]],
) -> list[tuple[int, int, int, float, int, int]]:
    """Co-citation neighbours: two records cited or mentioned by the same record, weighted 1/ln(1 + out-degree).
    Rows (rid, n, other, weight, how many records cite or mention both, the one of them with the fewest links)."""
    cites: dict[int, set[int]] = {}
    for src, rel, dst in edges:
        if rel in ("cites", "mentions", "refs", "bears_on"):
            cites.setdefault(src, set()).add(dst)
    score: dict[int, dict[int, list[Any]]] = {}  # a -> b -> [weight, shared, strongest shared source, its degree]
    for src in sorted(cites):
        targets = sorted(cites[src])
        if not 2 <= len(targets) <= RELATED_SOURCE_MAX:
            continue
        w = 1 / math.log(1 + len(targets))
        for a in targets:
            row = score.setdefault(a, {})
            for b in targets:
                if a != b:
                    got = row.setdefault(b, [0.0, 0, src, len(targets)])
                    got[0] += w
                    got[1] += 1
                    if len(targets) < got[3]:
                        got[2], got[3] = src, len(targets)
    out: list[tuple[int, int, int, float, int, int]] = []
    for a in sorted(score):
        best = sorted(score[a].items(), key=lambda kv: (-round(kv[1][0], 9), kv[0]))
        out += [
            (a, n, b, round(g[0], 4), g[1], g[2])
            for n, (b, g) in enumerate(best[:RELATED_KEEP])
        ]
    return out


def merged_records(
    snapshot: Path, man: dict[str, Any], stats: dict[str, int] | None = None
) -> list[dict[str, Any]]:
    """The snapshot's records, each work's copies (the works table next to it, if shipped) merged into one record
    (unified_tables.merge_work): the same paper from ccc, the corpus and a cited stub is one card."""
    from principia import unified_tables as T

    records = list(X.read_records(str(snapshot)))
    if stats is not None:
        stats["snapshot"] = len(records)
    wpath = snapshot.with_name(T.WORKS_FILE)
    if not wpath.is_file():
        return records
    want = ((man.get("tables") or {}).get("works") or {}).get("sha256")
    if want and X.sha256_file(str(wpath)) != want:
        raise ValueError(f"export-web refused: {wpath.name} does not match the manifest's sha256")
    return T.collapse(records, T.read_table(wpath))


def _aliases(r: dict[str, Any]) -> list[str]:
    """The other names of a merged record: its members' ids and cids (unified_tables.merge_work)."""
    return [str(x) for x in (r.get("extra") or {}).get("merged_from") or []]


def fill(db: sqlite3.Connection, records: list[dict[str, Any]]) -> None:
    """Insert records (already in rank order) and their ids, links and neighbours."""
    edges, external = _links(records)
    shown = almanac_ok(records, edges)
    for rid, raw in enumerate(records, 1):
        r = view(raw)
        text = r.get("text") or ""
        authors = [str(a) for a in r.get("authors") or []]
        ids = r.get("ids") or {}
        db.execute(
            "INSERT INTO card VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (
                rid,
                classify(r),
                r["source"],
                r.get("kind"),
                r.get("subkind"),
                r.get("trust"),
                r.get("status"),
                r.get("title") or "",
                who(authors),
                r.get("date"),
                r.get("url"),
                flags_of(r),
                _sig(r, "pagerank"),
                " ".join(text.split())[:SNIP],
                almanac_date(r),
                shown[rid - 1],
                has_lean(r),
            ),
        )
        # key_terms are search aids, already in the fts names column
        ex = {k: v for k, v in (r.get("extra") or {}).items() if k != "key_terms"}
        sig = {
            k: v for k, v in (r.get("signals") or {}).items() if "triage" not in k
        }
        # the snapshot fields no other column holds (a card column is never repeated here)
        fields = {k: raw[k] for k in ("quality", "parent", "stub") if raw.get(k)}
        if raw.get("title") and raw["title"] != r.get("title"):
            fields["title_as_given"] = raw["title"]
        if raw.get("url") and raw["url"] != r.get("url"):
            fields["url_as_given"] = raw["url"]
        db.execute(
            "INSERT INTO detail VALUES(?,?,?,?,?,?,?,?,?,?)",
            (
                rid,
                r.get("cid") or r["id"],
                text,
                X.sdb.json_col(authors),
                X.sdb.json_col({k: v for k, v in ids.items() if k in SHOWN_IDS}),
                X.sdb.json_col(r.get("tags")),
                X.sdb.json_col(ex),
                X.sdb.json_col(external[rid - 1][:40]),
                X.sdb.json_col(sig),
                X.sdb.json_col(fields),
            ),
        )
        keys = {((r.get("cid") or r["id"]).lower(), "cid")}  # the permalink
        keys |= {(a.lower(), "cid") for a in _aliases(r)}  # a merged copy's old permalink
        for scheme, vals in ids.items():
            if scheme == "github":  # a repo path: found through the title, never typed
                continue
            keys |= {(str(v).lower(), scheme) for v in vals}
        if (r.get("extra") or {}).get("lean_name"):
            keys.add((str(r["extra"]["lean_name"]).lower(), "lean"))
        db.executemany(
            "INSERT INTO ids VALUES(?,?,?)", [(v, s, rid) for v, s in sorted(keys)]
        )
        db.execute(
            "INSERT INTO fts(rowid,title,names,body,sur) VALUES(?,?,?,?,?)",
            (
                rid,
                textfold.fts_text(r.get("title")),
                textfold.fts_text(names_column(r)),
                textfold.fts_text(text),
                " ".join(dict.fromkeys(surname(a) for a in authors if surname(a))),
            ),
        )
    db.executemany("INSERT INTO outl VALUES(?,?,?)", edges)
    db.executemany(
        "INSERT INTO inl VALUES(?,?,?)", sorted((o, rel, s) for s, rel, o in edges)
    )
    db.executemany("INSERT INTO related VALUES(?,?,?,?,?,?)", related_rows(edges))
    views = [view(r) for r in records]
    arows = author_rows(views)
    db.executemany("INSERT INTO author VALUES(?,?,?)", arows)
    db.execute("INSERT INTO facet VALUES(0, ?)", (facet_blob(views, edges, arows),))


# ---------------------------------------------------------------------- facets (backlog #563)
# One gzip blob the page reads once (its pages are in the bootstrap): per rowid a small code for each facet, column after
# column, so counting the facets of a result set is a pass over the match's rowids in the browser, never a row read.
# Layout: 4-byte big-endian header length, the JSON header {n, dims: [{key, bytes, values?}]}, then each dim's array of
# n+1 codes (index = rowid; 1 or 2 bytes, little-endian). Code 0 is "none"; a value list maps code k to values[k-1].
# year: code = year - YEAR_BASE (0 = no year). lean: 2 = the record is Lean (a declaration, a Lean file: is:lean), 1 = it
# names a Lean declaration or a formalizes link touches it (has:lean takes 1 and 2). venue: the journal or venue.
# author: the first two authors' surnames among the author table's (code = 1 + index in its sorted surname list).
YEAR_BASE = 1800
FACET_DIMS = ("source", "kind", "trust", "venue", "year", "lean", "author", "author2")
LEAN_RELS = ("formalizes", "formalized_by")


def lean_codes(
    records: list[dict[str, Any]], edges: list[tuple[int, str, int]]
) -> list[int]:
    """Per record: 2 when it is Lean (the Lean class, a Lean file), 1 when it names a Lean declaration, claims Lean, comes
    with Lean files (extra.has_lean, #558) or a formalizes link touches it, else 0."""
    out = [
        2
        if classify(r) == CLS["lean"] or r.get("subkind") == "lean-file"
        else int(
            bool((r.get("extra") or {}).get("lean_name"))
            or bool((r.get("extra") or {}).get("has_lean"))
            or r.get("trust") == "lean-claimed"
        )
        for r in records
    ]
    for src, rel, dst in edges:
        if rel in LEAN_RELS:
            for i in (src - 1, dst - 1):
                out[i] = max(out[i], 1)
    return out


def _codes(values: list[str]) -> tuple[list[str], dict[str, int]]:
    vals = sorted({v for v in values if v})
    return vals, {v: i + 1 for i, v in enumerate(vals)}


def facet_blob(
    records: list[dict[str, Any]],
    edges: list[tuple[int, str, int]],
    authors: list[tuple[str, str, int]],
) -> bytes:
    """The facet columns the page filters on without touching the database: gzip of a 4-byte big-endian header length,
    the JSON header {n, dims}, then per dim one little-endian code per rowid (index 0 unused), 1 or 2 bytes wide. Code 0
    means none; read_facets() is the reader."""
    n = len(records)
    lean = lean_codes(records, edges)
    cols: dict[str, list[int]] = {}
    header: list[dict[str, Any]] = []
    for key, get in (
        ("source", lambda r: str(r.get("source") or "")),
        ("kind", lambda r: str(r.get("subkind") or r.get("kind") or "")),
        ("trust", lambda r: str(r.get("trust") or "")),
        ("venue", lambda r: " ".join(str((r.get("extra") or {}).get("venue") or "").split())),
    ):
        got = [get(r) for r in records]
        vals, code = _codes(got)
        cols[key] = [code.get(v, 0) for v in got]
        header.append({"key": key, "bytes": 1 if len(vals) < 256 else 2, "values": vals})
    years = []
    for r in records:
        y = str(r.get("date") or "")[:4]
        years.append(int(y) - YEAR_BASE if y.isdigit() and YEAR_BASE < int(y) < YEAR_BASE + 256 else 0)
    cols["year"] = years
    header.append({"key": "year", "bytes": 1, "base": YEAR_BASE})
    cols["lean"] = lean
    header.append({"key": "lean", "bytes": 1})
    names: dict[str, dict[str, int]] = {}
    for sn, name, k in authors:
        names.setdefault(sn, {})[name] = k
    surnames = sorted(names)
    scode = {sn: i + 1 for i, sn in enumerate(surnames)}
    shown = [max(names[sn], key=lambda nm: (names[sn][nm], nm)).split()[-1] for sn in surnames]
    firsts: list[list[int]] = [[], []]
    for r in records:
        got = [scode[sn] for a in r.get("authors") or [] if (sn := surname(str(a))) in scode]
        got = list(dict.fromkeys(got))[:2]
        for j in (0, 1):
            firsts[j].append(got[j] if j < len(got) else 0)
    ab = 1 if len(surnames) < 256 else 2
    cols["author"], cols["author2"] = firsts
    header.append({"key": "author", "bytes": ab, "values": surnames, "labels": shown})
    header.append({"key": "author2", "bytes": ab, "same_as": "author"})
    body = bytearray()
    for h in header:
        fmt = "<%d%s" % (n + 1, "B" if h["bytes"] == 1 else "H")
        body += struct.pack(fmt, 0, *cols[h["key"]])
    head = json.dumps({"n": n, "dims": header}, ensure_ascii=False, separators=(",", ":")).encode()
    return gzip.compress(struct.pack(">I", len(head)) + head + bytes(body), mtime=0)


def read_facets(blob: bytes) -> dict[str, Any]:
    """facet_blob back as {"n", "dims", "cols": {key: [code per rowid]}} (tests and `./p farmhand`)."""
    raw = gzip.decompress(blob)
    hl = struct.unpack(">I", raw[:4])[0]
    head = json.loads(raw[4 : 4 + hl])
    at, cols = 4 + hl, {}
    for h in head["dims"]:
        size = (head["n"] + 1) * h["bytes"]
        cols[h["key"]] = list(
            struct.unpack("<%d%s" % (head["n"] + 1, "B" if h["bytes"] == 1 else "H"), raw[at : at + size])
        )
        at += size
    return {**head, "cols": cols}


def tier_ranges(records: list[dict[str, Any]], copies: AbstractSet[str]) -> list[list[float]]:
    """[lo, hi, factor] rowid runs whose bm25 the page scales (records in rank order, rowid = index + 1); factor 1 runs
    are left out."""
    out: list[list[float]] = []
    by_cls: dict[int, list[int]] = {}
    for rid, r in enumerate(records, 1):
        by_cls.setdefault(classify(r), []).append(rid)
    for _c, rids in sorted(by_cls.items()):
        tiers = [tier_of(records[i - 1], copies) for i in rids]
        normal = [i for i, t in zip(rids, tiers) if t == TIER_NORMAL and _sig(records[i - 1], "pagerank") > 0]
        boost = normal[: max(0, int(len(rids) * BOOST_SHARE))]
        if boost:
            out.append([boost[0], boost[-1], BOOST_FACTOR])
        for t in (TIER_DEMOTED, TIER_COPY):
            ids = [i for i, tt in zip(rids, tiers) if tt == t]
            if ids:
                out.append([ids[0], ids[-1], TIER_FACTOR[t]])
    return out


# ---------------------------------------------------------------------- page layout (what the page prefetches)
def _varint(buf: bytes, i: int) -> tuple[int, int]:
    """SQLite's big-endian varint at buf[i] (1 to 9 bytes; the 9th byte gives all 8 bits) -> (value, next offset)."""
    v = 0
    for k in range(9):
        b = buf[i + k]
        if k == 8:
            return (v << 8) | b, i + 9
        v = (v << 7) | (b & 0x7F)
        if not b & 0x80:
            return v, i + k + 1
    return v, i


def _children(page: bytes, offset: int) -> list[int]:
    """Child page numbers of an interior B-tree page (0x02 index, 0x05 table); [] for a leaf."""
    kind = page[offset]
    if kind not in (2, 5):
        return []
    n = int.from_bytes(page[offset + 3 : offset + 5], "big")
    out = []
    for c in range(n):
        ptr = int.from_bytes(page[offset + 12 + 2 * c : offset + 14 + 2 * c], "big")
        out.append(int.from_bytes(page[ptr : ptr + 4], "big"))
    out.append(int.from_bytes(page[offset + 8 : offset + 12], "big"))
    return out


class Pages:
    """A built database file read as SQLite pages, to walk its B-trees (for the prefetch runs)."""

    def __init__(self, path: Path, size: int) -> None:
        self.data = path.read_bytes()
        self.size = size

    def page(self, n: int) -> tuple[bytes, int]:
        """(page n's bytes, offset of its B-tree header): page 1 starts with the 100-byte file header."""
        return self.data[(n - 1) * self.size : n * self.size], 100 if n == 1 else 0

    def tree(self, root: int) -> tuple[list[int], list[int]]:
        """(interior pages, leaf pages) of the B-tree rooted at `root`."""
        inner: list[int] = []
        leaves: list[int] = []
        todo = [root]
        while todo:
            n = todo.pop()
            kids = _children(*self.page(n))
            if kids:
                inner.append(n)
                todo += kids
            else:
                leaves.append(n)
        return inner, leaves


def runs(pages: set[int], gap: int = 2) -> list[list[int]]:
    """Sorted page numbers as [first, count] runs, joining runs separated by at most `gap` unwanted pages."""
    out: list[list[int]] = []
    for p in sorted(pages):
        if out and p - (out[-1][0] + out[-1][1]) <= gap:
            out[-1][1] = p - out[-1][0] + 1
        else:
            out.append([p, 1])
    return out


def prefetch_runs(path: Path, page_size: int = PAGE_SIZE) -> list[list[int]]:
    """Pages worth reading before the first query: every B-tree's interior pages, the FTS segment index and config,
    the FTS averages/structure leaf, and the schema."""
    db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    try:
        roots = dict(
            db.execute("SELECT name, rootpage FROM sqlite_schema WHERE rootpage > 0")
        )
    finally:
        db.close()
    pages = Pages(path, page_size)
    want = {1}
    for name, root in sorted(roots.items()):
        if name == "detail":  # read one record at a time
            continue
        inner, leaves = pages.tree(root)
        want.update(inner)
        if name in ("fts_idx", "fts_config", "meta"):
            want.update(leaves)
        if (
            name == "fts_data"
        ):  # rowids 1 (averages) and 10 (structure) sit in the leftmost leaf
            n = root
            while kids := _children(*pages.page(n)):
                n = kids[0]
            want.add(n)
    inner, leaves = pages.tree(1)
    want.update(inner + leaves)
    return runs(want)


def blob_runs(path: Path, table: str, page_size: int = PAGE_SIZE) -> list[list[int]]:
    """The pages holding every row of a small rowid table of blobs (its leaves and overflow chains), as [first, count]
    runs: the page fetches them side by side before reading the blob (one round trip instead of a chain of reads)."""
    db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    try:
        (root,) = db.execute(
            "SELECT rootpage FROM sqlite_schema WHERE name = ?", (table,)
        ).fetchone()
    finally:
        db.close()
    pages = Pages(path, page_size)
    inner, leaves = pages.tree(root)
    want = set(inner) | set(leaves)
    usable = page_size
    for leaf in leaves:
        buf, off = pages.page(leaf)
        if buf[off] != 13:  # a table leaf
            continue
        for c in range(int.from_bytes(buf[off + 3 : off + 5], "big")):
            at = int.from_bytes(buf[off + 8 + 2 * c : off + 10 + 2 * c], "big")
            size, at = _varint(buf, at)
            _rowid, at = _varint(buf, at)
            x = usable - 35
            if size <= x:
                continue
            m = ((usable - 12) * 32 // 255) - 23
            k = m + (size - m) % (usable - 4)
            local = k if k <= x else m
            nxt = int.from_bytes(buf[at + local : at + local + 4], "big")
            while nxt:
                want.add(nxt)
                nxt = int.from_bytes(pages.page(nxt)[0][:4], "big")
    return runs(want, gap=0)


def btree_runs(path: Path, limit: int = 2000) -> list[list[Any]]:
    """Which table or index owns which database pages, as [name, first page, page count] runs in page order (pages are
    1-based, like `prefetch`). The page's "stats for nerds" Analyze names the b-tree behind every page a statement read.
    Built from SQLite's dbstat table; [] when this SQLite has none or the file is so fragmented that the map would pass
    `limit` runs (a VACUUMed file has about 40: the map is a few hundred bytes)."""
    db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
    try:
        rows = db.execute("SELECT name, pageno FROM dbstat ORDER BY pageno").fetchall()
    except sqlite3.DatabaseError:
        return []
    finally:
        db.close()
    out: list[list[Any]] = []
    for name, page in rows:
        if out and out[-1][0] == name and out[-1][1] + out[-1][2] == page:
            out[-1][2] += 1
        else:
            out.append([name, page, 1])
    return out if len(out) <= limit else []


# ---------------------------------------------------------------------- bootstrap
CARD_COLS = (
    "rid",
    "cls",
    "source",
    "kind",
    "subkind",
    "title",
    "who",
    "date",
    "url",
    "flags",
    "snip",
    "adate",
)


def _cards(
    db: sqlite3.Connection, sql: str, args: tuple[Any, ...]
) -> list[dict[str, Any]]:
    q = "SELECT " + ",".join(CARD_COLS) + " FROM card " + sql
    return [
        {k: v for k, v in zip(CARD_COLS, row) if v not in (None, "")}
        for row in db.execute(q, args)
    ]


def top_notes(db: sqlite3.Connection, today: str) -> dict[str, Any]:
    """The project notes of the last week (else the last month) cited or mentioned by the most people, for the Almanac.
    Ranked by distinct authors of the records linking in (one run of machine-posted compute notes once gave a correction
    note 1,113 citers from one author), then distinct records (hits), PageRank, the newer note."""
    try:
        end = datetime.date.fromisoformat(today[:10])
    except ValueError:
        return {"days": 0, "cards": []}
    cols = ",".join(f"c.{k}" for k in CARD_COLS)
    for days in (7, 30):
        start = (end - datetime.timedelta(days=days)).isoformat()
        rows = db.execute(
            f"SELECT {cols}, count(DISTINCT i.other) AS hits, count(DISTINCT o.who) AS people "
            "FROM card c JOIN inl i ON i.rid = c.rid JOIN card o ON o.rid = i.other "
            "WHERE c.source = 'notes' AND c.date >= ? AND c.date <= ? GROUP BY c.rid "
            "ORDER BY people DESC, hits DESC, c.pr DESC, c.date DESC, c.rid LIMIT ?",
            (start, today[:10] + "~", TOP_NOTES_N),
        ).fetchall()
        if len(rows) >= 3 or days == 30:
            keys = (*CARD_COLS, "hits", "people")
            return {
                "days": days,
                "cards": [
                    {k: v for k, v in zip(keys, row) if v not in (None, "")}
                    for row in rows
                ],
            }
    return {"days": 0, "cards": []}  # not reached


def build_tag(meta: dict[str, str]) -> int:
    """A per-build tag for the header's user_version (offset 60), from the build's own description, so it is the same for
    the same snapshot and differs between builds. The page compares it on an unpinned address (HF `main`), where page 0
    may already belong to a newer build of the same size (worker.js open, pagestore.js headerMatches)."""
    raw = json.dumps(meta, sort_keys=True).encode()
    return int.from_bytes(hashlib.sha256(raw).digest()[:4], "big") & 0x7FFFFFFF


def bootstrap(db: sqlite3.Connection, built: str) -> dict[str, Any]:
    """What the page reads before the database: classes as rowid ranges, counts, newest and top records."""
    classes = []
    for i, (key, label, default) in enumerate(CLASSES):
        lo, hi, n = db.execute(
            "SELECT min(rid), max(rid), count(*) FROM card WHERE cls=?", (i,)
        ).fetchone()
        classes.append(
            dict(key=key, label=label, default=default, lo=lo or 0, hi=hi or -1, n=n)
        )
    today = built[:10] or "9999-12-31"
    return {
        "built_at": built,
        "records": sum(int(c["n"]) for c in classes),
        "classes": classes,
        "sources": dict(
            db.execute(
                "SELECT source, count(*) FROM card GROUP BY source ORDER BY source"
            )
        ),
        "kinds": dict(
            db.execute("SELECT kind, count(*) FROM card GROUP BY kind ORDER BY kind")
        ),
        "newest": _cards(
            db,
            "WHERE cls IN (0,1) AND almanac_ok AND adate <= ? ORDER BY adate DESC, rid LIMIT ?",
            (today + "~", NEWEST_N),
        ),
        "top": _cards(
            db, "WHERE cls=0 AND pr > 0 ORDER BY pr DESC, rid LIMIT ?", (TOP_N,)
        ),
        "top_notes": top_notes(db, today),
        # the page links ids with these (one table, also used for links outside the index)
        "id_urls": {**TARGET_URL, "note": NOTE_URL},
    }


# ---------------------------------------------------------------------- build
def duplicate_cids(db: sqlite3.Connection) -> list[str]:
    """cids (permalinks) that more than one card carries; empty when the build is sound (#591)."""
    return [
        r[0]
        for r in db.execute(
            "SELECT cid FROM detail GROUP BY cid HAVING count(*) > 1 ORDER BY cid"
        )
    ]


def build(
    snapshot: str | Path,
    outdir: str | Path,
    page_size: int = PAGE_SIZE,
    log: Callable[[str], None] = X.say,
) -> dict[str, Any]:
    """snapshot (unified_public.jsonl.gz, its manifest next to it) -> outdir/{unified_public.sqlite, bootstrap.json}."""
    t0 = time.time()
    snapshot, outdir = Path(snapshot), Path(outdir)
    problems = X.scan(snapshot)
    if problems:
        raise ValueError(
            f"export-web refused: {len(problems)} policy violations, e.g. {problems[:3]}"
        )
    mp = X.manifest_path(snapshot)
    man = json.loads(mp.read_text()) if mp.is_file() else {}
    X.verify_sha(snapshot, man)
    st: dict[str, int] = {}
    records = merged_records(snapshot, man, st)
    merged = st["snapshot"] - len(records)  # copies folded into another work's card (works table)
    log(
        f"export-web: {merged} snapshot records are copies of a work and fold into its card "
        "(extra.merged_from keeps their ids and cids, so links to them resolve)"
    )
    copies = copy_ids(records)
    records.sort(key=lambda r: _rank_key(r, copies))
    outdir.mkdir(parents=True, exist_ok=True)
    fd, tmpname = tempfile.mkstemp(dir=outdir, suffix=".tmp")
    os.close(fd)
    tmp = Path(tmpname)
    try:
        db = sqlite3.connect(tmp, isolation_level=None)
        db.execute(f"PRAGMA page_size={page_size}")
        db.execute("PRAGMA journal_mode=OFF")
        db.execute("PRAGMA synchronous=OFF")
        db.executescript(SCHEMA)
        db.execute("BEGIN")
        fill(db, records)
        db.execute("COMMIT")
        dup = duplicate_cids(db)
        if dup:
            log(
                f"export-web: WARNING {len(dup)} cid(s) on more than one card, e.g. {dup[:3]} "
                "(a search lists that id twice: rebuild the source that makes them, #591)"
            )
        db.executescript(INDEXES)
        db.execute("INSERT INTO fts(fts) VALUES('optimize')")
        commit = str(man.get("source_commit") or "")
        counts = dict(
            db.execute("SELECT cls, count(*) FROM card GROUP BY cls ORDER BY cls")
        )
        meta = {
            "built_at": str(man.get("built_at") or ""),
            "version": str(man.get("version") or ""),
            "release": str(man.get("release") or ""),
            "git_commit": commit,
            "git_short": commit[:10],
            "builder": BUILDER,
            "web_schema": WEB_SCHEMA,
            "schema_doc": SCHEMA_DOC,
            "snapshot_sha256": str(man.get("sha256") or ""),
            "records": str(len(records)),
            # snapshot records folded into another work's card (works table, unified_tables.merge_work): the sqlite holds
            # this many fewer rows than the jsonl, by design; their ids/cids are aliases of the card (extra.merged_from)
            "merged_copies": str(merged),
            "class_counts": json.dumps(
                {key: counts.get(i, 0) for i, (key, _, _) in enumerate(CLASSES)}
            ),
        }
        db.executemany("INSERT INTO meta VALUES(?,?)", sorted(meta.items()))
        tag = build_tag(meta)
        db.execute(f"PRAGMA user_version={tag}")
        db.execute("ANALYZE")
        db.execute("VACUUM")
        boot = bootstrap(db, meta["built_at"])
        db.close()
        boot["tiers"] = tier_ranges(records, copies)
        boot.update(
            version=meta["version"],
            release=meta["release"],
            git_commit=meta["git_commit"],
            builder=BUILDER,
            web_schema=WEB_SCHEMA,
            schema_doc=SCHEMA_DOC,
            db=DB_NAME,
            page_size=page_size,
            user_version=tag,
            bytes=tmp.stat().st_size,
            sha256=X.sha256_file(str(tmp)),
            prefetch=prefetch_runs(tmp, page_size),
            facet_pages=blob_runs(tmp, "facet", page_size),
        )
        if btrees := btree_runs(tmp):  # optional: older pages ignore it, a page without it says "unknown"
            boot["btrees"] = btrees
        os.chmod(tmp, 0o644)
        os.replace(tmp, outdir / DB_NAME)
    finally:
        tmp.unlink(missing_ok=True)
    (outdir / BOOTSTRAP).write_text(
        json.dumps(boot, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        + "\n",
        encoding="utf-8",
    )
    log(
        f"export-web: {len(records)} records, {boot['bytes'] / 1e6:.1f} MB, bootstrap "
        f"{(outdir / BOOTSTRAP).stat().st_size / 1e3:.0f} kB, {time.time() - t0:.1f}s -> {outdir}"
    )
    return boot
