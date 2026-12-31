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


# ---- #611: full-text lookup gaps (second paper, DOI/arXiv aliases, figshare)

TAO_W = {
    "key": "W2972077893",
    "citation": "Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum of Mathematics Pi",
    "ids": {"doi": "10.1017/fmp.2022.8", "oa": "W2972077893", "arxiv": "1909.03562"},
}
LAG = {
    "key": "W2076882011",
    "citation": "Jeffrey C. Lagarias (1985) The 3 x + 1 Problem and its Generalizations. American Mathematical Monthly",
    "ids": {"doi": "10.1080/00029890.1985.11971528"},
    "library_key": "lagarias1985-monthly",
}


@pytest.fixture
def fake_corpus(monkeypatch: pytest.MonkeyPatch):
    from principia import id_aliases

    recs: list[dict[str, Any]] = []
    table: dict[tuple[str, str], list[str]] = {}
    monkeypatch.setattr(pf, "_corpus_recs", lambda: recs)
    monkeypatch.setattr(id_aliases, "load", lambda path=None: table)
    monkeypatch.setattr(pf, "_unified_by_title", lambda s, t: None)
    pf.reset_index()
    yield recs, table
    pf.reset_index()


def test_old_row_second_paper_found_by_citation(
    lib: Path, tmp_path: Path, fake_corpus
) -> None:
    """#611 (1): rows from before the text columns had a second paper but no second link, so text2 stayed 'none'
    though work/library held it (lagarias1985-monthly, Tao, Thomas)."""
    recs, _ = fake_corpus
    recs += [TAO_W, LAG]
    put(lib, "lagarias1985-monthly")
    put(lib, "arxiv-1909.03562")
    tsv = tmp_path / "c.tsv"
    pf.write_tsv(
        tsv,
        [
            dict(
                note="n-a",
                link="arXiv:1909.03562",
                best_paper=TAO_W["citation"][:140],
                second_paper=LAG["citation"][:140],
                second_link="",
                text1="none",
                text2="none",
            ),
        ],
    )
    pf.fulltext_pass(tsv, fetch=False)
    (row,) = pf.read_tsv(tsv)
    assert row["second_link"] == "https://doi.org/10.1080/00029890.1985.11971528"
    assert row["text2"] == "work/library/lagarias1985-monthly/text.txt"
    assert row["text1"] == "work/library/arxiv-1909.03562/text.txt"


def test_journal_doi_link_finds_arxiv_text(lib: Path, fake_corpus) -> None:
    """#611 (2): https://doi.org/10.1017/fmp.2022.8 was 'no-route' though arxiv-1909.03562 is in the library."""
    recs, _ = fake_corpus
    recs.append(TAO_W)
    put(lib, "arxiv-1909.03562")
    rec = pf.record_for_link("https://doi.org/10.1017/fmp.2022.8")
    assert rec is TAO_W
    assert pf.locate(rec) == "work/library/arxiv-1909.03562/text.txt"
    # a unified record of the same work carrying only the DOI (stale library_key) finds it through its twin
    bare = {
        "key": "W2972077893",
        "ids": {"doi": "10.1017/fmp.2022.8"},
        "library_key": "oa-w2972077893",
    }
    assert pf.locate(bare) == "work/library/arxiv-1909.03562/text.txt"
    assert pf.fetch_target(bare)[:2] == ("arxiv-1909.03562", "arxiv")


def test_alias_table_gives_arxiv(lib: Path, fake_corpus) -> None:
    """id-aliases.tsv rows (OpenAlex locations) alias a W record to an arXiv id: general, not one hard-coded pair."""
    recs, table = fake_corpus
    w = {"key": "W1", "citation": "X (2020) Y. Journal", "ids": {"doi": "10.1/j"}}
    recs.append(w)
    table[("arxiv", "2001.00001")] = ["W1"]
    assert pf.fetch_target(w)[:2] == ("arxiv-2001.00001", "arxiv")
    put(lib, "arxiv-2001.00001")
    assert pf.locate(w) == "work/library/arxiv-2001.00001/text.txt"


def test_unknown_doi_asks_openalex_for_arxiv(lib: Path, fake_corpus) -> None:
    """A DOI the corpus lacks is still a fetch target; OpenAlex's arXiv link (mocked) routes it to arXiv."""
    rec = pf.record_for_link("https://doi.org/10.9/zz")
    assert rec == {"key": "doi:10.9/zz", "ids": {"doi": "10.9/zz"}}
    calls: list[tuple[str, str]] = []

    def one(lk: str, src: str, row: dict[str, Any]) -> tuple[bool, str]:
        calls.append((lk, src))
        put(lib, lk)
        return True, ""

    items: list[dict[str, Any]] = [
        {"link": "https://doi.org/10.9/zz", "citation": "c", "notes": []}
    ]
    pf.fetch_missing(
        items, one, arxiv_of=lambda d: "2101.00002" if d == "10.9/zz" else ""
    )
    assert calls == [("arxiv-2101.00002", "arxiv")] and items[0]["status"] == "fetched"


def test_arxiv_of_doi_needs_exactly_one(monkeypatch: pytest.MonkeyPatch) -> None:
    from principia import lit

    work = {
        "doi": "https://doi.org/10.1017/fmp.2022.8",
        "locations": [{"landing_page_url": "https://arxiv.org/abs/1909.03562v3"}],
    }
    monkeypatch.setattr(lit, "fetch_json", lambda url, **kw: work)
    assert pf.arxiv_of_doi("10.1017/fmp.2022.8") == "1909.03562"
    work["locations"].append({"landing_page_url": "https://arxiv.org/abs/2001.00009"})
    assert pf.arxiv_of_doi("10.1017/fmp.2022.8") == ""


def test_figshare_doi_routes_to_figshare(fake_corpus) -> None:
    """#611 (3): Shoukat 35306224 was listed no-open-pdf; a figshare DOI now has its own route."""
    rec = {"key": "W7250741907", "ids": {"doi": "10.6084/m9.figshare.35306224"}}
    tgt = pf.fetch_target(rec)
    assert (
        tgt is not None
        and tgt[1] == "figshare"
        and tgt[2]["doi"] == "10.6084/m9.figshare.35306224"
    )


def test_unified_citation_resolves_to_index_record(
    fake_corpus, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(
        pf,
        "_unified_by_title",
        lambda s, t: {"key": f"{s}:x"} if t.startswith("Erd") else None,
    )
    rec = pf.record_for_citation(
        "[sc statement/conjecture] Erdős–Szekeres on the least binomial gcd"
    )
    assert rec == {"key": "sc:x"} and pf.locate(rec) == "index:sc:x"


def test_locate_accepts_record_objects_that_are_not_dicts(
    lib: Path, fake_corpus
) -> None:
    """Full suite, 31 Dec: library_keys spread a record with {**r}; sweep records only promise .get(), so 14 sweep
    tests skipped every note with "'R' object is not a mapping"."""

    class R:
        def __init__(self, d: dict[str, Any]) -> None:
            self.d = d

        def get(self, k: str, default: Any = None) -> Any:
            return self.d.get(k, default)

    put(lib, "arxiv-1234.5")
    assert pf.locate(R({"key": "W1", "ids": {"arxiv": "1234.5"}})) == (
        "work/library/arxiv-1234.5/text.txt"
    )
