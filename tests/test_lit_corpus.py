"""lit corpus + prior over a tiny fixture index (no network)."""
import json

import pytest

from principia import corpus, lit

RECS = [
    {"key": "W1", "citation": "Jeffrey C. Lagarias (1985) The 3x+1 problem and its generalizations. Amer. Math. Monthly",
     "year": 1985, "refereed": "y", "ids": {"doi": "10.2307/2322189"}, "cited_by_count": 500,
     "abstract": "A survey of the 3x+1 problem.", "fulltext": "y", "library_key": "lag",
     "statements": [{"kind": "Theorem", "num": "D", "text": "The density constant is 0.9659066 for the Syracuse stopping time."}],
     "constants": ["0.9659066"]},
    {"key": "W2", "citation": "A. Petojevic, S. Tamura (2026) Coalescence of orbits for Collatz-type maps. arXiv",
     "year": 2026, "refereed": "preprint", "ids": {"arxiv": "2611.39424"}, "cited_by_count": 1,
     "abstract": "We study balanced coalescence for generalized Collatz maps.", "fulltext": "n",
     "statements": [{"kind": "Proposition", "num": "11.10", "text": "Under balanced coalescence the chain is absorbed almost surely."}],
     "constants": []},
    {"key": "W3", "citation": "X Y (2000) Unrelated ergodic theory. J", "year": 2000, "refereed": "y", "ids": {"oa": "W3"},
     "abstract": "Mixing of flows on manifolds.", "fulltext": "n", "statements": [], "constants": ["1.2345"]},
]


@pytest.fixture
def idx(tmp_path, monkeypatch):
    p = tmp_path / "INDEX.jsonl"
    p.write_text("\n".join(json.dumps(r) for r in RECS))
    lib = tmp_path / "lib" / "lag"
    lib.mkdir(parents=True)
    (lib / "text.txt").write_text("intro\nthe stopping time constant appears here\nend\n")
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(p))
    monkeypatch.setenv("PRINCIPIA_CORPUS_LIBRARY", str(tmp_path / "lib"))
    corpus._CACHE.clear()
    return p


def test_search_ranks_phrase_and_statement(idx):
    h = corpus.search_hits("balanced coalescence")
    assert h[0]["title"].startswith("A. Petojevic") and h[0]["kind"] == "Prop 11.10"
    assert all("ergodic" not in x["title"] for x in h)
    assert h[0]["id"] == "arXiv:2611.39424"


def test_missing_index(tmp_path, monkeypatch, capsys):
    monkeypatch.setenv("PRINCIPIA_CORPUS_INDEX", str(tmp_path / "none.jsonl"))
    assert corpus.run_lit("x", 3) == 1
    assert "corpus index not built" in capsys.readouterr().err
    with pytest.raises(lit.Unavailable):
        lit.src_corpus("x", 3, {})


def test_modes_and_fulltext(idx, capsys):
    corpus.run_lit("stopping time", 3, "fulltext")
    out = capsys.readouterr().out
    assert "Lagarias" in out and "text.txt:2" in out
    corpus.run_lit("stopping time", 3, "brief")
    assert len(capsys.readouterr().out.strip().splitlines()) == 1


def test_lit_main_corpus(idx, capsys):
    assert lit.main(["corpus", "balanced", "coalescence", "--long"]) == 0
    assert "Petojevic" in capsys.readouterr().out


def test_constants_tolerate_rounding():
    assert corpus.constants_of("we get 0.96590 and 1976 and 12") == ["0.96590"]
    assert corpus.num_match("0.96590", "0.9659066")
    assert corpus.num_match("0.9659066", "0.9659")
    assert not corpus.num_match("0.9670", "0.9659066")
    assert not corpus.num_match("0.5", "0.5")  # too few digits to mean anything


def test_prior_free_text(idx, capsys):
    assert corpus.prior_main(["0.96590"]) == 0
    out = capsys.readouterr().out
    assert "Lagarias" in out and "constant 0.96590 matches Lagarias 1985 Thm D" in out
    assert "ergodic" not in out


def test_prior_note_id(idx, monkeypatch, capsys):
    monkeypatch.setattr(corpus, "prior_text", lambda a: "We prove balanced coalescence gives absorption almost surely.")
    assert corpus.prior_main(["n-abc123"]) == 0
    assert "Petojevic" in capsys.readouterr().out
