"""principia/ccc_ids.py: ids for ccchallenge cards without any, verified matches only (fake API answers, no network)."""

from pathlib import Path
from typing import Any

from principia import ccc_ids as C

CARD = {
    "key": "Garner1985",
    "title": "On heights in the Collatz $3n + 1$ problem",
    "authors": ["Lynn E. Garner"],
    "year": "1985",
    "doi": None,
    "arxiv": None,
}


def oa(
    title: str, year: int, author: str, doi: str = "10.1016/s0012-365x(85)80020-0"
) -> dict[str, Any]:
    return {
        "id": "https://openalex.org/W2050669740",
        "doi": f"https://doi.org/{doi}",
        "display_name": title,
        "publication_year": year,
        "authorships": [{"author": {"display_name": author}}],
        "ids": {},
    }


def getter(
    oa_results: list[dict[str, Any]], cr_items: list[dict[str, Any]] | None = None
) -> C.GetJson:
    def get(url: str, host: str) -> Any:
        if host == "api.openalex.org":
            return {"results": oa_results}
        return {"message": {"items": cr_items or []}}

    return get


def test_verified_match_needs_title_author_and_year() -> None:
    good = oa("On heights in the Collatz 3n + 1 problem", 1985, "Lynn Evan Garner")
    m = C.resolve(CARD, getter([good]))
    assert (
        m
        and m["doi"] == "10.1016/s0012-365x(85)80020-0"
        and m["openalex"] == "W2050669740"
    )
    assert (
        C.resolve(
            CARD,
            getter(
                [oa("On heights in the Collatz 3n + 1 problem", 1990, "Lynn Garner")]
            ),
        )
        is None
    )
    assert (
        C.resolve(
            CARD,
            getter(
                [oa("On heights in the Collatz 3n + 1 problem", 1985, "Someone Else")]
            ),
        )
        is None
    )
    assert (
        C.resolve(
            CARD,
            getter([oa("Stopping times in the Collatz problem", 1985, "Lynn Garner")]),
        )
        is None
    )


def test_crossref_when_openalex_has_no_verified_match() -> None:
    item = {
        "DOI": "10.1/X",
        "title": ["On heights in the Collatz 3n+1 problem"],
        "author": [{"family": "Garner"}],
        "issued": {"date-parts": [[1986]]},
    }
    m = C.resolve(CARD, getter([], [item]))
    assert m and m["doi"] == "10.1/x" and m["via"] == "crossref"


def test_run_writes_matches_and_misses_and_links(tmp_path: Path) -> None:
    other = {
        **CARD,
        "key": "Nobody2000",
        "title": "A paper nobody indexed",
        "authors": ["A Nobody"],
        "year": "2000",
    }
    has_doi = {**CARD, "key": "Tao2022", "doi": "https://doi.org/10.1017/fmp.2022.8"}
    good = oa("On heights in the Collatz 3n + 1 problem", 1985, "Lynn Evan Garner")

    def get(url: str, host: str) -> Any:
        if "nobody" in url:
            return {"results": [], "message": {"items": []}}
        return getter([good])(url, host)

    ids, miss = tmp_path / "ids.tsv", tmp_path / "miss.tsv"
    n, found = C.run(
        [CARD, other, has_doi],
        get,
        ids_path=ids,
        unmatched_path=miss,
        say=lambda m: None,
    )
    assert (n, found) == (2, 1)
    table = C.read_ids(ids)
    assert set(table) == {"Garner1985"}
    assert "Nobody2000" in miss.read_text() and "Garner1985" not in miss.read_text()
    assert C.links_for("Garner1985", table) == [
        ("same_as", "doi:10.1016/s0012-365x(85)80020-0")
    ]
    assert C.links_for("Nobody2000", table) == []
    # a second run looks up only the miss
    n2, _ = C.run(
        [CARD, other], get, ids_path=ids, unmatched_path=miss, say=lambda m: None
    )
    assert n2 == 1


def test_title_fold_ignores_tex_and_accents() -> None:
    assert C.fold("The $3x + 1$ problem: Böhm") == "the 3x 1 problem bohm"
    assert C.title_score("The 3x+1 problem", "The $3x+1$ Problem") == 1.0


def test_ccc_source_adds_resolved_ids_as_same_as_links(monkeypatch: Any) -> None:
    from principia.litsrc import local

    monkeypatch.setattr(
        local,
        "_rows",
        lambda path: [
            CARD,
            {**CARD, "key": "Tao2022", "doi": "https://doi.org/10.1/t"},
        ],
    )
    monkeypatch.setattr(
        C,
        "read_ids",
        lambda path=C.IDS_FILE: {
            "Garner1985": {
                "key": "Garner1985",
                "doi": "10.1/g",
                "arxiv": "",
                "openalex": "W2",
            }
        },
    )
    recs = {r["id"]: r for r in local.Ccc().records()}
    assert recs["ccc:Garner1985"]["links"] == [
        {"rel": "same_as", "target": "doi:10.1/g"}
    ]
    assert recs["ccc:Tao2022"]["links"] == [
        {"rel": "same_as", "target": "doi:10.1/t"}
    ]  # its own id wins
