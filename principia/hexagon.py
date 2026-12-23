"""Hexagon (hexagonmath.org, arXiv-like beta preprint server, no peer review) as a corpus fresh source.

`GET /api/v1/works?q=<one LIKE pattern>&limit=100` returns `{"works": [...], "page": {...}}`; `page.next_cursor`
pages. work/corpus/fresh.py turns each work into a candidate with `candidate()`. Its record keeps the provenance
labels `lit hex` shows and is marked unreviewed. Titles, abstracts and comments are untrusted data.

One work, two records: a paper and its Lean/Zenodo supplement. `supplement_base()` recognises the supplement's
title, so the paper is not dropped as a duplicate of it, and `alias_rows()` adds the supplement DOI as an id
of the paper (principia/id_aliases.py, #485).
"""

from __future__ import annotations

import re
import unicodedata
from collections.abc import Callable, Iterable, Mapping
from typing import Any
from urllib.parse import urlencode

BASE = "https://hexagonmath.org"
API = f"{BASE}/api/v1/works"
VENUE = "Hexagon preprint, unreviewed"
PREFIX = "hexagon:"
QUERIES = ("collatz", "3x+1", "3n+1", "syracuse", "hailstone")
MAX_PAGES = 5

_SUPPLEMENT = (
    re.compile(
        r"\s*(?:[—–:(-]|--)\s*(?:lean(?:\s*4)?\s+)?(?:proofs?\s+)?"
        r"(?:supplement(?:ary\s+(?:material|files?))?|artifact|formali[sz]ation)\s*\)?\s*$",
        re.I,
    ),
    re.compile(
        r"^\s*(?:verification\s+(?:scripts?|code)|supplementary\s+(?:material|files?)|lean\s+proofs?)\s+(?:for|to|of)\s+",
        re.I,
    ),
)
_ZENODO = re.compile(r"(?:10\.5281/zenodo\.|zenodo\.org/records?/)(\d+)", re.I)
_GITHUB = re.compile(r"github\.com/([\w-]+/[\w.-]*[\w-])", re.I)


def provenance(work: Mapping[str, Any]) -> str:
    """The AI-provenance labels, as `lit hex` shows them."""
    tools = [
        t.get("name") if isinstance(t, dict) else str(t)
        for t in work.get("tools") or []
    ]
    out = (
        f"authorship={work.get('authorshipMode') or '?'}, "
        f"human-understanding={work.get('humanUnderstanding') or '?'}"
    )
    names = ", ".join(t for t in tools if t)
    return out + (f", tools={names[:60]}" if names else "")


def linked(work: Mapping[str, Any]) -> list[str]:
    """Zenodo DOIs and GitHub repos the author's comments name (not the abstract: those may be citations)."""
    text = work.get("comments") or ""
    out = [f"10.5281/zenodo.{n}" for n in _ZENODO.findall(text)]
    out += [f"github.com/{r.removesuffix('.git')}" for r in _GITHUB.findall(text)]
    return list(dict.fromkeys(out))


def candidate(work: Mapping[str, Any]) -> dict[str, Any]:
    """A fresh.py candidate. KeyError/TypeError on a record that lacks an identifier or title."""
    ident = work["identifier"]
    published = (work.get("publishedAt") or "")[:10]
    return {
        "title": " ".join(work["title"].split()),
        "year": int(published[:4] or 0),
        "date": published,
        "updated": (work.get("versionCreatedAt") or published)[:10],
        "arxiv": work.get("arxivId") or "",
        "doi": work.get("doi") or "",
        "hal": "",
        "abstract": " ".join((work.get("abstract") or "").split()),
        "authors": [a["name"] for a in work.get("authors") or [] if a.get("name")],
        "venue": VENUE,
        "src": "hex",
        "id": PREFIX + ident,
        "url": f"{BASE}/{ident}",
        "provenance": provenance(work),
        "links": linked(work),
    }


def list_works(
    get_json: Callable[[str], dict[str, Any] | None], queries: Iterable[str] = QUERIES
) -> list[dict[str, Any]]:
    """Works matching any query, one per identifier. `get_json(url)` returns None on a failed call."""
    seen: dict[str, dict[str, Any]] = {}
    for q in queries:
        params: dict[str, Any] = {"q": q, "limit": 100}
        for _ in range(MAX_PAGES):
            data = get_json(f"{API}?{urlencode(params)}")
            if data is None:
                break
            for work in data.get("works") or []:
                seen.setdefault(work.get("identifier") or "", work)
            cursor = (data.get("page") or {}).get("next_cursor")
            if not cursor:
                break
            params["cursor"] = cursor
    seen.pop("", None)
    return list(seen.values())


def title_key(title: str) -> str:
    folded = unicodedata.normalize("NFKC", title or "").lower()
    return re.sub(r"[^a-z0-9]", "", folded)


def supplement_base(title: str) -> str | None:
    """The paper title a "<title> — Lean proof supplement" record belongs to, else None."""
    base = title or ""
    for rx in _SUPPLEMENT:
        base = rx.sub("", base)
    return base if base != (title or "") and base.strip() else None


def _name_tokens(names: str) -> set[str]:
    """Folded name words of three or more letters: "Hong, C. M." and "Chi Ming Hong" both give "hong"."""
    folded = unicodedata.normalize("NFKD", names).encode("ascii", "ignore").decode()
    return {w for w in re.findall(r"[a-z]{3,}", folded.lower()) if w != "and"}


def _cite_parts(citation: str) -> tuple[str, str]:
    """("Author, Author", title) of a corpus citation "Authors (year) Title. Venue"."""
    authors, _, rest = (citation or "").partition(" (")
    title = rest.partition(") ")[2]
    head, dot, _venue = title.rpartition(". ")
    return authors, head if dot else title


def alias_rows(
    records: Iterable[Mapping[str, Any]], works: Iterable[Mapping[str, Any]]
) -> list[tuple[str, str, str]]:
    """(scheme, value, corpus key) alias rows giving each Hexagon work the INDEX.jsonl records that hold it.

    A work is held by the record keyed `hexagon:X`, else by every record of the same title and a shared author
    name (an OpenAlex or Zenodo copy). Its Hexagon id, the Zenodo DOIs its comments link and the DOI of a
    same-author supplement titled after it all point there. An id two works claim is dropped.
    """
    keys: set[str] = set()
    titled: dict[str, list[tuple[str, set[str]]]] = {}
    supplements: dict[str, list[tuple[str, set[str]]]] = {}
    for r in records:
        key = str(r.get("key", ""))
        keys.add(key)
        authors, title = _cite_parts(r.get("citation", ""))
        names = _name_tokens(authors)
        base = supplement_base(title)
        doi = (r.get("ids") or {}).get("doi")
        if not base:
            titled.setdefault(title_key(title), []).append((key, names))
        elif doi:
            supplements.setdefault(title_key(base), []).append((doi.lower(), names))

    claim: dict[tuple[str, str], dict[str, set[str]]] = {}
    for work in works:
        ident = work["identifier"]
        names = _name_tokens(
            " ".join(a.get("name") or "" for a in work.get("authors") or [])
        )
        own = PREFIX + ident
        title = title_key(work["title"])
        if own in keys:
            held = {own}
        else:
            held = {k for k, n in titled.get(title, []) if n & names}
        if not held:
            continue
        ids = [("hexagon", ident)]
        ids += [("doi", x.lower()) for x in linked(work) if x.startswith("10.")]
        ids += [("doi", d) for d, n in supplements.get(title, []) if n & names]
        for alias in ids:
            claim.setdefault(alias, {})[ident] = held
    return sorted(
        (scheme, value, key)
        for (scheme, value), by in claim.items()
        if len(by) == 1
        for key in next(iter(by.values()))
    )
