"""Ids for ccchallenge.org cards that list none (#567): a title + author + year lookup, verified matches only.

    ./p corpus ccc-ids [--limit N] [--again]     resolve the cards without a DOI or arXiv id

Each card is looked up on OpenAlex (title search, year +-1), then Crossref when OpenAlex has no verified match. A match
must pass all three checks: title similarity >= TITLE_MIN (TeX and punctuation folded), a shared author surname, and
the year within +-1. Matches go to work/lit/ccc-ids.tsv (tracked; the `ccc` index source adds them as same_as links,
so the card merges with the corpus copy of the paper); misses to work/lit/ccc-unmatched.tsv. Requests are paced
through lit.fetch (principia/pacer.py; 429s back off), with lit's generic User-Agent and no contact details.
"""

from __future__ import annotations

import argparse
import csv
import difflib
import re
import unicodedata
import urllib.parse
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from principia import paths

IDS_FILE = paths.ROOT / "work" / "lit" / "ccc-ids.tsv"
UNMATCHED_FILE = paths.ROOT / "work" / "lit" / "ccc-unmatched.tsv"
TITLE_MIN = 0.9
COLS = ("key", "doi", "openalex", "arxiv", "via", "score", "title")
OA = "https://api.openalex.org/works"
CR = "https://api.crossref.org/works"
Row = dict[str, Any]
GetJson = Callable[[str, str], Any]  # (url, pacing host) -> parsed JSON


def fold(s: str) -> str:
    """Lower-case ASCII words: TeX commands, $, accents and punctuation dropped."""
    s = re.sub(r"\\[a-zA-Z]+|[${}^_\\]", " ", s or "")
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode()
    return " ".join(re.sub(r"[^a-z0-9]+", " ", s.lower()).split())


def title_score(a: str, b: str) -> float:
    fa, fb = fold(a), fold(b)
    if not fa or not fb:
        return 0.0
    # a subtitle on one side only ("Title: subtitle") should not sink a true match
    r = difflib.SequenceMatcher(None, fa, fb).ratio()
    short, long_ = sorted((fa, fb), key=len)
    return max(r, 0.95) if len(short) >= 25 and long_.startswith(short) else r


def surnames(authors: Iterable[str]) -> set[str]:
    """Name tokens (3+ letters) of a card's authors; cards write 'Last, First', 'First Last' or split them."""
    out: set[str] = set()
    for a in authors:
        out |= {t for t in fold(str(a)).split() if len(t) >= 3}
    return out


def author_match(card: list[str], found: list[str]) -> bool:
    mine = surnames(card)
    if not mine:
        return False
    theirs: set[str] = set()
    for a in found:
        toks = fold(str(a)).split()
        if toks:
            theirs.add(
                toks[-1]
            )  # a found author's surname: the last word of "First Last" or the Crossref family
    return bool(mine & theirs)


def verified(card: Row, cand: Row) -> float:
    """The title score when all three checks pass, else 0."""
    try:
        y, cy = int(card.get("year") or 0), int(cand.get("year") or 0)
    except (TypeError, ValueError):
        return 0.0
    if not y or not cy or abs(y - cy) > 1:
        return 0.0
    if not author_match(card.get("authors") or [], cand.get("authors") or []):
        return 0.0
    s = title_score(card.get("title") or "", cand.get("title") or "")
    return s if s >= TITLE_MIN else 0.0


def _arxiv_of(doi: str) -> str:
    m = re.match(r"10\.48550/arxiv\.(.+)", doi, re.I)
    return m.group(1) if m else ""


def openalex_candidates(card: Row, get: GetJson) -> list[Row]:
    y = int(card.get("year") or 0)
    p = {
        "search": fold(card["title"])[:200],
        "per_page": "5",
        "select": "id,doi,display_name,publication_year,authorships,ids",
    }
    if y:
        p["filter"] = f"publication_year:{y - 1}-{y + 1}"
    d = get(OA + "?" + urllib.parse.urlencode(p), "api.openalex.org") or {}
    out = []
    for r in d.get("results") or []:
        doi = re.sub(r"^https?://doi\.org/", "", r.get("doi") or "", flags=re.I)
        ax = str((r.get("ids") or {}).get("arxiv") or "").rsplit("/", 1)[-1]
        out.append(
            {
                "title": r.get("display_name") or "",
                "year": r.get("publication_year"),
                "authors": [
                    (a.get("author") or {}).get("display_name") or ""
                    for a in r.get("authorships") or []
                ],
                "doi": doi.lower(),
                "openalex": str(r.get("id") or "").rsplit("/", 1)[-1],
                "arxiv": ax or _arxiv_of(doi),
                "via": "openalex",
            }
        )
    return out


def crossref_candidates(card: Row, get: GetJson) -> list[Row]:
    au = " ".join(sorted(surnames(card.get("authors") or [])))
    p = {
        "query.bibliographic": f"{fold(card['title'])[:200]} {au}".strip(),
        "rows": "5",
        "select": "DOI,title,author,issued",
    }
    d = get(CR + "?" + urllib.parse.urlencode(p), "api.crossref.org") or {}
    out = []
    for r in (d.get("message") or {}).get("items") or []:
        yr = (((r.get("issued") or {}).get("date-parts") or [[None]])[0] or [None])[0]
        doi = str(r.get("DOI") or "").lower()
        out.append(
            {
                "title": " ".join(r.get("title") or [""]),
                "year": yr,
                "authors": [
                    a.get("family") or a.get("name") or ""
                    for a in r.get("author") or []
                ],
                "doi": doi,
                "openalex": "",
                "arxiv": _arxiv_of(doi),
                "via": "crossref",
            }
        )
    return out


def resolve(card: Row, get: GetJson) -> Row | None:
    """The best verified match for a card, or None."""
    for source in (openalex_candidates, crossref_candidates):
        try:
            cands = source(card, get)
        except Exception:  # noqa: BLE001  one source failing falls through to the next
            cands = []
        scored = [(verified(card, c), c) for c in cands]
        scored = [(s, c) for s, c in scored if s and (c["doi"] or c["openalex"])]
        if scored:
            s, c = max(scored, key=lambda sc: sc[0])
            return {**c, "score": round(s, 3)}
    return None


def cards(index_rows: Iterable[Row]) -> list[Row]:
    """Cards without a DOI or arXiv id."""
    return [
        r
        for r in index_rows
        if r.get("key") and r.get("title") and not r.get("doi") and not r.get("arxiv")
    ]


def read_ids(path: Path = IDS_FILE) -> dict[str, Row]:
    try:
        with open(path, encoding="utf-8", newline="") as f:
            rows = [r for r in csv.DictReader(f, delimiter="\t") if r.get("key")]
    except OSError:
        return {}
    return {r["key"]: r for r in rows}


def links_for(key: str, table: dict[str, Row] | None = None) -> list[tuple[str, str]]:
    """same_as links of a resolved card (empty for others)."""
    r = (read_ids() if table is None else table).get(key)
    if not r:
        return []
    out = [("same_as", f"doi:{r['doi']}")] if r.get("doi") else []
    out += [("same_as", f"arxiv:{r['arxiv']}")] if r.get("arxiv") else []
    if r.get("openalex") and not out:
        out.append(("same_as", f"openalex:{r['openalex']}"))
    return out


def _write(path: Path, cols: tuple[str, ...], rows: list[Row]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(
            f, cols, delimiter="\t", extrasaction="ignore", lineterminator="\n"
        )
        w.writeheader()
        for r in sorted(rows, key=lambda r: r["key"]):
            w.writerow(r)


def run(
    index_rows: list[Row],
    get: GetJson,
    limit: int | None = None,
    again: bool = False,
    ids_path: Path = IDS_FILE,
    unmatched_path: Path = UNMATCHED_FILE,
    say: Callable[[str], None] = print,
) -> tuple[int, int]:
    """Resolve the cards not resolved yet -> (looked up, matched). Writes both tsv files."""
    have = {} if again else read_ids(ids_path)
    todo = [c for c in cards(index_rows) if c["key"] not in have]
    if limit is not None:
        todo = todo[:limit]
    missed: list[Row] = []
    found = 0
    for i, c in enumerate(todo, 1):
        m = resolve(c, get)
        if m:
            have[c["key"]] = {**m, "key": c["key"], "title": c["title"]}
            found += 1
        else:
            missed.append(
                {
                    "key": c["key"],
                    "year": c.get("year") or "",
                    "authors": "; ".join(map(str, c.get("authors") or [])),
                    "title": c["title"],
                    "url": c.get("url") or "",
                }
            )
        if i % 25 == 0:
            say(f"ccc-ids: {i}/{len(todo)} looked up, {found} matched")
            _write(ids_path, COLS, list(have.values()))
    _write(ids_path, COLS, list(have.values()))
    resolved = set(have)
    old_missed = []
    try:
        with open(unmatched_path, encoding="utf-8", newline="") as f:
            old_missed = [r for r in csv.DictReader(f, delimiter="\t") if r.get("key")]
    except OSError:
        pass
    done = {m["key"] for m in missed}
    keep = [r for r in old_missed if r["key"] not in resolved and r["key"] not in done]
    _write(unmatched_path, ("key", "year", "authors", "title", "url"), keep + missed)
    return len(todo), found


def _lit_get(url: str, host: str) -> Any:
    from principia import lit

    return lit.fetch_json(url, pace=host)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="principia corpus ccc-ids", description=__doc__.split("\n\n")[0]
    )
    ap.add_argument("--limit", type=int)
    ap.add_argument("--again", action="store_true", help="look up resolved cards too")
    a = ap.parse_args(argv)
    rows = _index_rows()
    n, found = run(rows, _lit_get, a.limit, a.again)
    total = len(cards(rows))
    have = len(read_ids())
    print(
        f"ccc-ids: {n} looked up, {found} matched; {have}/{total} cards without ids now resolved -> {IDS_FILE}"
    )
    return 0


def _index_rows() -> list[Row]:
    import json

    from principia import lit

    try:
        d = json.loads(Path(lit._ccc_index_path()).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    rows = d.get("rows") if isinstance(d, dict) else d
    return rows if isinstance(rows, list) else []
