"""Full text for prior-sweep candidates, digest-note skip, evidence-once scoring (backlog #604)."""

from pathlib import Path
from typing import Any

import pytest

from principia import corpus, prior_fulltext as pf, prior_sweep as ps


@pytest.fixture
def lib(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.setattr(corpus, "library_dir", lambda: tmp_path / "library")
    monkeypatch.setattr(pf, "fetch_list_path", lambda: tmp_path / "fetch.tsv")
    return tmp_path / "library"


def put(lib: Path, key: str, n: int = 5000) -> None:
    (lib / key).mkdir(parents=True, exist_ok=True)
    (lib / key / "text.txt").write_text("x " * (n // 2))


def test_locate_library_index_and_none(lib: Path) -> None:
    put(lib, "arxiv-1234.5")
    put(lib, "arxiv-9999.9", n=100)  # a scan: too little text
    assert (
        pf.locate({"key": "W1", "ids": {"arxiv": "1234.5"}})
        == "work/library/arxiv-1234.5/text.txt"
    )
    assert pf.locate({"key": "W2", "ids": {"arxiv": "9999.9"}}) == "none"
    assert pf.locate({"key": "W3", "ids": {}}) == "none"
    assert pf.locate({"key": "pa:collaboration/x"}) == "index:pa:collaboration/x"
    assert pf.locate(None) == "none"


def test_digest_note_detected_by_author_and_title() -> None:
    t = "Prior-art sweep, rows 105–207 of the 29/30 Dec corpus refresh: notes paired with new papers"
    assert pf.is_digest_note("mali", t) and pf.is_digest_note("mali", "## " + t)
    assert pf.is_digest_note(
        "mali", "From the @mali coordinator: prior-art sweep of 3 Jan"
    )
    assert not pf.is_digest_note(
        "anton", t
    )  # someone else's note about a sweep is a real note
    assert not pf.is_digest_note("mali", "Referee of n-ac6db6c973: no gap found")
    assert not pf.is_digest_note(
        "mali", "Find the missing step: prior-art for the floor"
    )


def test_sweep_skips_digests_and_counts_them(tmp_path: Path) -> None:
    notes = [
        {
            "id": "n-1111111111",
            "author": "mali",
            "title": "Prior-art sweep, list B",
            "created_at": 1_700_000_000_000,
        },
        {
            "id": "n-2222222222",
            "author": "mali",
            "title": "Referee of x",
            "created_at": 1_700_000_100_000,
        },
    ]
    ranked: list[str] = []

    def prior(text: str, n: int = 8, min_sig: int = 0) -> tuple[list, list, list]:
        ranked.append(text)
        return [], [], []

    st: dict[str, Any] = {}
    ps.sweep(
        since_last=True,
        state_path=tmp_path / "s.json",
        search=lambda *a, **k: {"notes": notes},
        body_fn=lambda nid: "body " + nid,
        prior_fn=prior,
        tsv_path=str(tmp_path / "c.tsv"),
        progress=0,
        stats=st,
    )
    assert ranked == ["body n-2222222222"] and st["digests"] == ["n-1111111111"]
    assert "n-1111111111" in ps.load_state(tmp_path / "s.json")["swept"]


def test_rows_carry_text_columns(lib: Path, tmp_path: Path) -> None:
    put(lib, "arxiv-1234.5")
    a = dict(key="W1", citation="Leen (2026) X", ids={"arxiv": "1234.5"})
    b = dict(key="W2", citation="Tamura (2026) Y", ids={"doi": "10.1/y"})

    def prior(text: str, n: int = 8, min_sig: int = 0) -> tuple[list, list, list]:
        return [(a, 48.0, ["constant"]), (b, 30.0, ["claim"])], [], []

    notes = [
        {
            "id": "n-aaaaaaaaaa",
            "author": "x",
            "title": "t",
            "created_at": 1_700_000_000_000,
        }
    ]
    tsv = tmp_path / "c.tsv"
    ps.sweep(
        since_last=True,
        state_path=tmp_path / "s.json",
        search=lambda *a, **k: {"notes": notes},
        body_fn=lambda nid: "pair",
        prior_fn=prior,
        tsv_path=str(tsv),
        progress=0,
    )
    (row,) = pf.read_tsv(tsv)
    assert row["text1"] == "work/library/arxiv-1234.5/text.txt"
    assert row["text2"] == "none" and row["second_link"] == "https://doi.org/10.1/y"


def test_fetch_pass_fetches_then_lists_the_rest(lib: Path, tmp_path: Path) -> None:
    tsv = tmp_path / "c.tsv"
    rows = [
        dict(
            note="n-a",
            link="arXiv:1111.1",
            best_paper="P1",
            second_link="pa:x",
            second_paper="Q",
            text1="none",
            text2="index:pa:x",
        ),
        dict(
            note="n-b", link="arXiv:1111.1", best_paper="P1", text1="none", text2="none"
        ),
        dict(
            note="n-c",
            link="https://doi.org/10.1/closed",
            best_paper="P2",
            text1="none",
            text2="none",
        ),
    ]
    pf.write_tsv(tsv, rows)
    calls: list[str] = []

    def fake_fetch(
        lk: str, src: str, row: dict[str, Any]
    ) -> tuple[bool, str]:  # no network in tests
        calls.append(lk)
        put(lib, lk)
        return True, ""

    recs = {"arXiv:1111.1": {"key": "arXiv:1111.1", "ids": {"arxiv": "1111.1"}}}
    res = pf.fulltext_pass(
        tsv, fetch_one=fake_fetch, resolve=lambda link: recs.get(link)
    )
    assert calls == ["arxiv-1111.1"] and res["fetched"] == 1
    out = pf.read_tsv(tsv)
    assert out[0]["text1"] == out[1]["text1"] == "work/library/arxiv-1111.1/text.txt"
    assert out[2]["text1"] == "none"
    (item,) = res["missing"]
    assert (
        item["link"] == "https://doi.org/10.1/closed" and item["status"] == "no-route"
    )
    listed = (tmp_path / "fetch.tsv").read_text()
    assert "10.1/closed" in listed and "arXiv:1111.1" not in listed


def test_fetch_failure_is_listed_not_guessed(lib: Path) -> None:
    def rec(link: str) -> dict[str, Any]:
        return {"key": link, "ids": {"arxiv": "2.2"}}

    items: list[dict[str, Any]] = [
        {"link": "arXiv:2.2", "citation": "P", "notes": ["n-a"]}
    ]
    pf.fetch_missing(items, lambda *a: (False, "HTTPError: 403"), resolve=rec)
    assert items[0]["status"] == "unreachable" and "403" in items[0]["detail"]
    items2: list[dict[str, Any]] = [{"link": "arXiv:2.2", "citation": "P", "notes": []}]
    pf.fetch_missing(items2, dry_run=True, resolve=rec)
    assert items2[0]["status"] == "planned"


def test_spelled_out_numbers_are_not_claim_words() -> None:
    """B17 notes ('divisor-count hundred-sixty-seventh-power phase sums') matched Shaw's 'seventy years' and Phi7 'seventh': 30-32."""
    f = corpus.drop_number_words
    assert (
        "hundred"
        not in f("divisor-count hundred-sixty-seventh-power phase sums").lower()
    )
    assert "seventy" not in f("divisor-count hundred-seventy-fourth-power").lower()
    assert "two-hundred" not in f("divisor-count two-hundred-fifth-power").lower()
    assert "seventy" not in f("over seventy years").lower()
    assert "first meeting" in f(
        "the first meeting with the owner"
    )  # content words stay
    assert "seventh cyclotomic" in f("the seventh cyclotomic polynomial")
    assert "second" in f("a second-order map") and "two" in f("two arms")


def test_drop_numwords_reaches_the_claims(monkeypatch: pytest.MonkeyPatch) -> None:
    seen: list[str] = []
    monkeypatch.setattr(corpus, "load", lambda: type("I", (), {"recs": []})())
    monkeypatch.setattr(corpus, "claims_of", lambda t: (seen.append(t), [])[1])
    monkeypatch.setattr(corpus, "free_claims", lambda t: [])
    monkeypatch.setattr(corpus, "const_hits", lambda idx, c: [])
    monkeypatch.setattr(corpus, "_db_sig", lambda p: 1)
    monkeypatch.setattr(
        corpus, "_shared_index", lambda sig: __import__("types").SimpleNamespace()
    )
    monkeypatch.setattr("principia.unified_parts.active", lambda ix: False)
    text = "B17 divisor-count hundred-sixty-seventh-power phase sums landed with seventy checks."
    corpus.unified_prior(text, lit_only=True)
    corpus.unified_prior(text, lit_only=True, drop_numwords=True)
    assert (
        "hundred" in seen[0] and "hundred" not in seen[1] and "seventy" not in seen[1]
    )


def test_need_list_keeps_non_papers_apart() -> None:
    """31 Dec: `need:` listed atlas:P-W06 (no paper) and labelled Tao's DOI paper non-paper."""
    items: list[dict[str, Any]] = [
        {"link": link, "citation": "c", "notes": ["n-a"]}
        for link in ("https://doi.org/10.1017/fmp.2022.8", "atlas:P-W06")
    ]
    pf.fetch_missing(items, resolve=lambda link: None)
    assert [i["status"] for i in items] == ["no-route", "non-paper"]
    need, other = pf.need_lines(items)
    assert need.startswith("  need: https://doi.org/") and "atlas" not in need
    assert other.startswith("  not papers") and "atlas:P-W06" in other
