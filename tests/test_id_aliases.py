"""Id aliases (#485): a work answers to all its ids."""

from pathlib import Path
from typing import Any

import pytest

from principia import id_aliases as A
from principia import paths
from principia import unified as U
from principia.litsrc.base import record

ROWS = [
    {"key": "W1", "doi": "10.5281/zenodo.21017295", "arxiv": "", "zenodo": ""},
    {"key": "W2", "doi": "10.2139/ssrn.7497758", "arxiv": "", "zenodo": ""},
    {"key": "W3", "doi": "10.1000/owned", "arxiv": "", "zenodo": ""},
]


def work(key: str, *urls: str, arxiv: str | None = None) -> dict[str, Any]:
    return {
        "id": f"https://openalex.org/{key}",
        "ids": {"arxiv": arxiv} if arxiv else {},
        "locations": [{"landing_page_url": u} for u in urls],
    }


def test_derive_versions_repositories_arxiv_hexagon() -> None:
    works = [
        work(
            "W1",
            "https://doi.org/10.5281/zenodo.21017295",
            "https://doi.org/10.5281/zenodo.21017296",
        ),
        work(
            "W2",
            "https://hexagonmath.org/2610.00523",
            "https://doi.org/10.5281/zenodo.22871622",
            arxiv="https://arxiv.org/abs/2303.03203",
        ),
    ]
    assert A.derive(ROWS, works) == [
        ("arxiv", "2303.03203", "W2"),
        ("doi", "10.5281/zenodo.21017296", "W1"),
        ("doi", "10.5281/zenodo.22871622", "W2"),
        ("hexagon", "2610.00523", "W2"),
    ]


def test_derive_never_guesses_between_works() -> None:
    both = "https://doi.org/10.1000/shared"
    works = [work("W1", both, "https://doi.org/10.1000/owned"), work("W2", both)]
    assert A.derive(ROWS, works) == []  # claimed twice, or owned by another record


def test_hexagon_query_forms() -> None:
    assert A.parse_hexagon("Hexagon 2612.00599") == ("hexagon", "2612.00599")
    assert A.parse_hexagon("hexagon:2610.00249v1") == ("hexagon", "2610.00249")
    assert A.parse_hexagon("2612.00599") is None
    assert A.parse_hexagon("hexagon p-adic kit") is None


def test_keys_for(tmp_path: Path) -> None:
    p = tmp_path / "t.tsv"
    A.write_table(
        p, [("doi", "10.5281/zenodo.2", "W1"), ("hexagon", "2612.00599", "W2")]
    )
    assert A.keys_for("zenodo", "2", direct=False, path=p) == ["W1"]
    assert A.keys_for("doi", "10.5281/ZENODO.2", direct=True, path=p) == ["W1"]
    assert A.keys_for("arxiv", "2612.00599", direct=False, path=p) == ["W2"]
    assert (
        A.keys_for("arxiv", "2612.00599", direct=True, path=p) == []
    )  # a real arXiv hit wins
    assert A.keys_for("doi", "10.1/x", direct=False, path=tmp_path / "none.tsv") == []


def test_fetch_batches_and_fails_whole() -> None:
    calls: list[str] = []

    def get(url: str) -> dict[str, Any]:
        calls.append(url)
        return {"results": [{"id": "x"}]}

    assert len(A.fetch_works([f"W{i}" for i in range(A.BATCH + 1)], get, sleep=0)) == 2
    assert len(calls) == 2

    def broken(url: str) -> dict[str, Any]:
        raise OSError("down")

    with pytest.raises(OSError):
        A.fetch_works(["W1"], broken, sleep=0)


def test_lit_local_finds_a_record_by_any_of_its_ids(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    b.insert(
        record(
            "corpus",
            "W2",
            "work",
            "paper",
            trust="refereed",
            title="A. Shaik (2026) Density",
        )
    )
    b.regroup()
    b.close()
    monkeypatch.setattr(paths, "ROOT", tmp_path)
    A.write_table(
        tmp_path / A.TABLE,
        [("doi", "10.5281/zenodo.22871622", "W2"), ("hexagon", "2610.00523", "W2")],
    )
    for q in (
        "10.5281/zenodo.22871622",
        "zenodo:22871622",
        "Hexagon 2610.00523",
        "2610.00523",
    ):
        hits = U.local_search(q, path=tmp_path / "u.sqlite")[0]
        assert [h["id"] for h in hits] == ["corpus:W2"], q
