"""Id aliases (#485): one work answers to all its ids (Zenodo concept and version DOIs, its DOI on another
repository, its arXiv id, its Hexagon id), though a corpus record stores only one or two of them.

`work/lit/id-aliases.tsv` (tracked, `scheme value corpus-key`) is read at lookup time, so no index rebuild is needed.
`python -m principia.id_aliases --write` rebuilds it (also a soft step of the nightly refresh) from OpenAlex's
`doi`, `ids.arxiv` and `locations` of every corpus work with an OpenAlex W key: about 60 batched calls.
An alias that another corpus record owns, or that two works claim, is dropped: never guess between works.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import sys
import time
import urllib.parse
from collections.abc import Callable, Iterable, Mapping
from pathlib import Path
from typing import Any

from principia import hexagon, paths
from principia.litkit import idents

TABLE = Path("work") / "lit" / "id-aliases.tsv"
HEADER = "# scheme\tvalue\tcorpus key"
SCHEMES = ("doi", "arxiv", "hexagon")  # a zenodo id is looked up as its DOI
API = "https://api.openalex.org/works"
BATCH = 50
PACE = 0.5
_HEX_URL = re.compile(r"hexagonmath\.org/(\d{4}\.\d{5})", re.I)
_HEX_QUERY = re.compile(
    r"\s*hex(?:agon)?(?:\s*:\s*|\s+)(\d{4}\.\d{5})(?:v\d+)?\s*", re.I
)

Alias = tuple[str, str]  # scheme, canonical value
_CACHE: dict[str, tuple[float, dict[Alias, list[str]]]] = {}


def parse_hexagon(q: str) -> Alias | None:
    """`hexagon:2612.00599`, `Hexagon 2612.00599v1` -> ("hexagon", "2612.00599"), else None."""
    m = _HEX_QUERY.fullmatch(q or "")
    return ("hexagon", m.group(1)) if m else None


def ids_in(values: Iterable[str | None]) -> set[Alias]:
    """Aliasable ids in a work's URLs and DOI/arXiv strings."""
    out: set[Alias] = set()
    for v in values:
        if not v:
            continue
        m = _HEX_URL.search(v)
        if m:
            out.add(("hexagon", m.group(1)))
            continue
        found = idents.find_all(v, ("doi", "arxiv"))
        out |= {
            (s, x.lower() if s == "doi" else x)
            for s, xs in found.items()
            if s in SCHEMES
            for x in xs
        }
    return out


def work_ids(work: Mapping[str, Any]) -> set[Alias]:
    """All aliasable ids of one OpenAlex work object."""
    urls = [work.get("doi"), (work.get("ids") or {}).get("arxiv")]
    urls += [loc.get("landing_page_url") for loc in work.get("locations") or []]
    return ids_in(urls)


def row_ids(row: Mapping[str, str]) -> set[Alias]:
    """The ids a papers.tsv row already carries (the index finds these directly)."""
    out: set[Alias] = set()
    for scheme in ("doi", "arxiv", "zenodo"):
        ids: dict[str, list[str]] = {}
        idents.add(ids, scheme, row.get(scheme) or "")
        out |= {
            (s, x.lower() if s == "doi" else x)
            for s, xs in ids.items()
            if s in SCHEMES
            for x in xs
        }
    return out


def derive(
    rows: Iterable[Mapping[str, str]], works: Iterable[Mapping[str, Any]]
) -> list[tuple[str, str, str]]:
    """(scheme, value, corpus key) rows: ids OpenAlex gives a corpus work that no corpus record carries itself."""
    own = {r["key"]: row_ids(r) for r in rows}
    owned = set().union(*own.values())
    claim: dict[Alias, set[str]] = {}
    for w in works:
        key = str(w.get("id") or "").rsplit("/", 1)[-1]
        if key in own:
            for alias in work_ids(w):
                claim.setdefault(alias, set()).add(key)
    return sorted(
        (s, v, next(iter(ks)))
        for (s, v), ks in claim.items()
        if len(ks) == 1 and (s, v) not in owned
    )


def fetch_works(
    keys: list[str],
    get: Callable[[str], dict[str, Any]] | None = None,
    sleep: float = PACE,
) -> list[dict[str, Any]]:
    """OpenAlex works for W keys, BATCH per call, paced. Any failed call raises: never write a partial table."""
    from principia import http

    getter = get or http.get_json
    out: list[dict[str, Any]] = []
    for i in range(0, len(keys), BATCH):
        q = urllib.parse.urlencode(
            {
                "filter": "openalex_id:" + "|".join(keys[i : i + BATCH]),
                "select": "id,doi,ids,locations",
                "per-page": BATCH,
            }
        )
        out += getter(f"{API}?{q}").get("results", [])
        if sleep:
            time.sleep(sleep)
    return out


def write_table(path: Path, rows: Iterable[tuple[str, str, str]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "\n".join([HEADER] + ["\t".join(r) for r in rows]) + "\n", encoding="utf-8"
    )


def load(path: Path | None = None) -> dict[Alias, list[str]]:
    """{(scheme, value): [corpus keys]} of the table, cached by mtime; {} when there is none."""
    p = path or paths.ROOT / TABLE
    try:
        mtime = p.stat().st_mtime
    except OSError:
        return {}
    hit = _CACHE.get(str(p))
    if hit and hit[0] == mtime:
        return hit[1]
    out: dict[Alias, list[str]] = {}
    for line in p.read_text(encoding="utf-8").splitlines():
        cell = line.split("\t")
        if not line.startswith("#") and len(cell) >= 3:
            out.setdefault((cell[0], cell[1]), []).append(cell[2])
    _CACHE[str(p)] = (mtime, out)
    return out


def keys_for(
    scheme: str, value: str, direct: bool, path: Path | None = None
) -> list[str]:
    """Corpus keys answering to an id. A bare `26NN.NNNNN` reads as arXiv; when nothing holds it directly
    (`direct` false) and no arXiv alias exists, it is tried as a Hexagon id."""
    table = load(path)
    if scheme == "zenodo":
        scheme, value = "doi", f"10.5281/zenodo.{value}"
    value = value.lower() if scheme == "doi" else value
    keys = table.get((scheme, value), [])
    if not keys and not direct and scheme == "arxiv":
        keys = table.get(("hexagon", re.sub(r"v\d+$", "", value)), [])
    if scheme == "hexagon" and not keys:  # a Hexagon paper's own record needs no table row
        keys = [hexagon.PREFIX + value]
    return keys


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Rebuild work/lit/id-aliases.tsv from OpenAlex (network, ~1 min)."
    )
    ap.add_argument(
        "--write", action="store_true", help="write the table (else a dry run)"
    )
    args = ap.parse_args(argv)
    from principia import corpus

    csv.field_size_limit(10**9)
    with open(corpus.corpus_file("papers.tsv"), encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
    keys = [r["key"] for r in rows if re.fullmatch(r"W\d+", r["key"])]
    table = derive(rows, fetch_works(keys))
    # Hexagon papers and their supplements are one work: these rows deliberately include owned supplement DOIs
    with open(corpus.index_path(), encoding="utf-8") as f:
        records = [json.loads(line) for line in f if line.strip()]
    from principia import http

    def paced(url: str) -> dict[str, Any]:
        time.sleep(1.0)
        return http.get_json(url)

    works = hexagon.list_works(paced)
    table = sorted(set(table) | set(hexagon.alias_rows(records, works)))
    counts = {s: sum(t[0] == s for t in table) for s in SCHEMES}
    print(f"{len(table)} aliases for {len(keys)} OpenAlex works: {counts}")
    if args.write:
        write_table(paths.ROOT / TABLE, table)
    else:
        print("dry run; --write to update " + str(TABLE), file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
