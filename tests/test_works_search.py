"""Search collapses on works (backlog #291 steps 7 and 8): twins of one work are one hit with an `also` list, signals merge
at work level, a judged `differ` pair stays two hits, live hits join their work through xref, and graph nodes are works."""

from __future__ import annotations

from pathlib import Path

import pytest

from principia import graphwalk as gw
from principia import unified as U
from principia import works as W
from principia.litsrc.base import record


def _paper(
    src: str,
    nid: str,
    title: str,
    text: str = "",
    doi: str | None = None,
    arxiv: str | None = None,
) -> dict:
    links = ([("same_as", f"doi:{doi}")] if doi else []) + (
        [("same_as", f"arxiv:{arxiv}")] if arxiv else []
    )
    return record(
        src,
        nid,
        "work",
        "paper",
        trust="refereed" if src == "corpus" else "curated",
        title=title,
        text=text,
        date="2022",
        links=links,
    )


def _rows(*pairs: tuple[str, str, str]) -> list[W.Row]:
    return [
        W.Row(w, rid, role, "founder", "auto", "2026-12-19") for w, rid, role in pairs
    ]


def _build(tmp_path: Path, recs: list[dict]) -> U.Index:
    b = U.Builder(tmp_path / "u.sqlite", log=lambda m: None)
    for r in recs:
        b.insert(r)
    b.regroup()
    b.close()
    return U.Index(tmp_path / "u.sqlite")


TAO_TEXT = "almost all orbits of the Collatz map attain almost bounded values"


@pytest.fixture
def tao(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> U.Index:
    """Tao-style twins that share no id and have different titles: only the ledger knows they are one work."""
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    ix = _build(
        tmp_path,
        [
            _paper(
                "corpus",
                "W1",
                "Terence Tao (2022) Almost all orbits of the Collatz map attain almost bounded values. Forum Math Pi",
                TAO_TEXT,
                doi="10.1017/fmp.2022.8",
            ),
            _paper(
                "ccc",
                "Tao2022",
                "Tao: orbits of the Collatz map are almost bounded for almost all starts",
                TAO_TEXT,
                arxiv="1909.03562",
            ),
            _paper(
                "oam",
                "A9",
                "Almost all Collatz orbits attain almost bounded values (preprint)",
                TAO_TEXT,
            ),
            _paper(
                "corpus",
                "W2",
                "Someone (2020) Unrelated paper on the Collatz map",
                "an unrelated paper about the Collatz map",
            ),
        ],
    )
    ix.works = W.Membership(
        _rows(
            ("work:aaa", "corpus:W1", "vor"),
            ("work:aaa", "ccc:Tao2022", "card"),
            ("work:aaa", "oam:A9", "preprint"),
            ("work:bbb", "corpus:W2", "vor"),
        )
    )
    return ix


def test_twins_of_one_work_are_one_hit_with_also(tao: U.Index) -> None:
    hits = [
        h
        for h in tao.search("Collatz almost bounded orbits", 10)
        if h["kind"] == "work"
    ]
    tw = [h for h in hits if h.get("work") == "work:aaa"]
    assert len(tw) == 1, [h["id"] for h in hits]
    h = tw[0]
    assert (
        h["id"] == "corpus:W1"
    )  # the version of record heads the work, whichever copy scored first
    assert set(h["also"]) == {"ccc:Tao2022", "oam:A9"}
    assert set(h["sources"]) == {"corpus", "ccc", "oam"}
    assert "grp" in h and "grp_weak" in h  # the --json contract keeps its fields


def test_also_line_in_text_output(tao: U.Index) -> None:
    h = next(
        h
        for h in tao.search("Collatz almost bounded orbits", 10)
        if h.get("work") == "work:aaa"
    )
    line = next(x for x in U.fmt_hit(h).splitlines() if x.strip().startswith("also:"))
    assert "ccc:Tao2022" in line and "oam:A9" in line


def test_card_does_not_head_the_work_when_it_scores_first(tao: U.Index) -> None:
    # a query that matches the ccc card's own title best: the hit is still headed by the refereed record
    h = next(
        h
        for h in tao.search("Tao orbits almost bounded for almost all starts", 10)
        if h.get("work") == "work:aaa"
    )
    assert h["id"] == "corpus:W1" and "ccc:Tao2022" in h["also"]


def test_signals_merge_at_work_level(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    claim = _paper(
        "ccc",
        "C1",
        "A proof of the Collatz conjecture, complete",
        "we prove the Collatz conjecture in full",
    )
    ix = _build(
        tmp_path,
        [
            _paper(
                "corpus",
                "P1",
                "Q (2024) Collatz iteration proof notes",
                "we prove the Collatz conjecture in full",
            ),
            claim,
        ],
    )
    ix.works = W.Membership(
        _rows(("work:c", "corpus:P1", "vor"), ("work:c", "ccc:C1", "card"))
    )
    hits = [h for h in ix.search("Collatz conjecture proof", 10) if h["kind"] == "work"]
    assert len(hits) == 1
    s = hits[0]["signals"]
    assert s.get("claims_full_proof") or s.get(
        "grp_claims"
    )  # a claim by any copy flags the work


def test_judged_differ_pair_stays_two_hits(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Two records with the same DOI would share a build-time grp; the ledger (a judged `differ`, as in
    work/lit/works-overrides.txt: 'differ corpus:doi:10.5281/zenodo.17971540 corpus:doi:10.5281/zenodo.24482756') wins."""
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    ov = W.parse_overrides(
        "differ corpus:D1 corpus:D2   # different titles/abstracts (follow-up)\n"
    )
    assert ("corpus:D1", "corpus:D2", "") in ov.differ
    ix = _build(
        tmp_path,
        [
            _paper(
                "corpus",
                "D1",
                "Author (2026) Part one of a Collatz series",
                "collatz series part one",
                doi="10.5281/zenodo.1",
            ),
            _paper(
                "corpus",
                "D2",
                "Author (2026) Part two of a Collatz series",
                "collatz series part two",
                doi="10.5281/zenodo.1",
            ),
        ],
    )
    g1, g2 = (
        ix.db.execute("SELECT grp FROM records WHERE id=?", (r,)).fetchone()[0]
        for r in ("corpus:D1", "corpus:D2")
    )
    assert g1 == g2  # the old grouping would have merged them
    ix.works = W.Membership(
        _rows(("work:d1", "corpus:D1", "vor"), ("work:d2", "corpus:D2", "vor"))
    )
    hits = [
        h["id"] for h in ix.search("Collatz series part", 10) if h["kind"] == "work"
    ]
    assert sorted(hits) == ["corpus:D1", "corpus:D2"]
    ix.works = W.Membership()  # no ledger: the build-time group applies, as before
    assert (
        len([h for h in ix.search("Collatz series part", 10) if h["kind"] == "work"])
        == 1
    )


def test_lookup_collapses_on_work(tao: U.Index) -> None:
    hits = tao.lookup("doi", "10.1017/fmp.2022.8")
    assert [h["id"] for h in hits] == ["corpus:W1"]


# ---------------------------------------------------------------- live hits (step 8)
def test_live_hit_joins_its_work_through_xref(tao: U.Index) -> None:
    """The live hit carries only an arXiv id. The shown copy (corpus) has none; the ccc copy does, and xref names it."""
    local = [
        h
        for h in tao.search("Collatz almost bounded orbits", 10)
        if h.get("work") == "work:aaa"
    ]
    assert local and "arxiv" not in local[0]["ids"]
    remote = [
        {
            "source": "arxiv",
            "title": "A totally different looking live title",
            "arxiv": "1909.03562v2",
        },
        {
            "source": "arxiv",
            "title": "Unknown live paper about something else entirely",
            "arxiv": "2001.00001",
        },
    ]
    keep = U.drop_local_twins(local, remote, tao)
    assert [r["arxiv"] for r in keep] == ["2001.00001"]
    assert "arxiv" in local[0]["sources"]


def test_live_cids_reads_xref_and_idmap(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(tmp_path / "u.sqlite"))
    ix = _build(
        tmp_path,
        [
            _paper(
                "corpus", "W1", "Tao (2022) Orbits", TAO_TEXT, doi="10.1017/fmp.2022.8"
            )
        ],
    )
    assert U.live_cids(ix, {"doi": "10.1017/FMP.2022.8"}) == ["corpus:W1"]
    assert U.live_cids(ix, {"doi": "10.1/nothing"}) == []


def test_title_fallback_only_for_idless_live_hits() -> None:
    local = [
        {
            "id": "ccc:Z",
            "source": "ccc",
            "sources": ["ccc"],
            "title": "Statistical properties of the 3x+1 problem",
            "ids": {},
        }
    ]
    idless = {
        "source": "mo",
        "title": "Statistical properties of the 3x+1 problem (Sinai)",
    }
    with_id = {
        "source": "arxiv",
        "title": "Statistical properties of the 3x+1 problem",
        "arxiv": "1234.5678",
    }
    keep = U.drop_local_twins(local, [idless, with_id])
    assert keep == [with_id]  # a live hit with its own ids joins by id, never by title
    assert "mo" in local[0]["sources"]


# ---------------------------------------------------------------- graph nodes are works
def test_graph_collapses_nodes_by_work(tao: U.Index) -> None:
    g = gw.load(tao.path, members=tao.works)
    assert (
        g.node("corpus:W1")
        == g.node("ccc:Tao2022")
        == g.node("oam:A9")
        == g.node("work:aaa")
    )
    assert g.node("corpus:W2") != g.node("corpus:W1")
    n = g.node("corpus:W1")
    assert (
        n is not None and g.rids[n] == "corpus:W1"
    )  # the version of record represents the node


# ---------------------------------------------------------------- the ledger reader
def test_membership_reads_ledger(tmp_path: Path) -> None:
    p = tmp_path / "works.tsv"
    p.write_text(
        W.HEADER
        + "\nwork:x\tcorpus:A\tvor\tfounder\tauto\t2026-12-19\nwork:x\tccc:B\tcard\tstrong:doi\tauto\t2026-12-19\n"
    )
    m = W.membership(p)
    assert m.work_of("ccc:B") == "work:x" and m.siblings("ccc:B") == ["corpus:A"]
    assert m.rank("corpus:A") < m.rank("ccc:B")
    assert not W.membership(tmp_path / "missing.tsv")
