"""result cards: loader, card lines in lit corpus / prior, lit cards filters, build_public (fixtures only)."""
import io
import pathlib
import importlib.util
import json
from pathlib import Path

import pytest

from principia import cards, corpus, lit
from tests.test_lit_corpus import RECS, idx  # noqa: F401  (idx fixture)


def card(key, rid, **kw):
    c = {"paper_key": key, "result_id": rid, "kind": "theorem", "map": "T", "objects": ["orbit"], "quantifier": "all_n",
         "claim": "Something about residue classes.", "constants": [], "conditional_on": None, "refereed": True,
         "world_blind": "unknown", "rosetta_terms": [], "project_links": [], "confidence": 0.9,
         "statement_source": "text", "ocr_quality": "good"}
    c.update(kw)
    return c


CARDS = [
    card("W1", "Thm D", quantifier="lower_bound_count",
         constants=[{"name": "alpha", "value": "0.84", "role": "exponent"}],
         project_links=[{"target": "n-abc", "relation": "cousin", "basis": "note_cites"}]),
    card("W1", "Thm 2"), card("W1", "Thm 3"), card("W1", "Thm 4"), card("W1", "Thm 5"),
    card("W9", "Thm 1", map="C"),  # unmatched key
]


@pytest.fixture
def cf(tmp_path, monkeypatch):
    p = tmp_path / "cards.jsonl"
    p.write_text("\n".join(json.dumps(c) for c in CARDS))
    monkeypatch.setenv("PRINCIPIA_CARDS", str(p))
    cards._CACHE.clear()
    return p


def test_index_and_unmatched(cf):
    assert len(cards.for_paper("W1")) == 5
    assert cards.unmatched({r["key"] for r in RECS}) == ["W9"]
    assert cards.for_paper(None) == []


def test_card_lines_cap():
    ls = cards.card_lines([c for c in CARDS if c["paper_key"] == "W1"])
    assert len(ls) == 4 and ls[-1].startswith("card: +2 more")
    assert "alpha=0.84 (exponent)" in ls[0] and "cousin:n-abc[note_cites]" in ls[0]


def test_lit_corpus_shows_and_json(idx, cf, capsys):  # noqa: F811
    assert lit.main(["corpus", "density constant stopping time", "--long"]) == 0
    out = capsys.readouterr().out
    assert "card: Thm D lower_bound_count/T" in out and "+2 more" in out
    assert lit.main(["corpus", "density constant stopping time", "--json"]) == 0
    hit = json.loads(capsys.readouterr().out)["hits"][0]
    assert len(hit["cards"]) == 5 and hit["key"] == "W1"


def test_prior_shows_cards(idx, cf, capsys):  # noqa: F811
    assert corpus.main(["The density constant is 0.9659066 for the Syracuse stopping time"]) == 0
    assert "card: Thm D" in capsys.readouterr().out


def test_no_cards_file(idx, tmp_path, monkeypatch, capsys):  # noqa: F811
    monkeypatch.setenv("PRINCIPIA_CARDS", str(tmp_path / "none.jsonl"))
    cards._CACHE.clear()
    assert lit.main(["corpus", "balanced coalescence"]) == 0
    assert "card:" not in capsys.readouterr().out


def test_lit_cards_filters(cf, capsys):
    assert lit.main(["cards", "--quantifier", "lower_bound_count", "--role", "exponent", "--min-const", "0.5"]) == 0
    out = capsys.readouterr().out
    assert "W1 Thm D" in out and "-- 1 card(s)" in out
    assert lit.main(["cards", "--map", "C", "--json"]) == 0
    rows = [json.loads(l) for l in capsys.readouterr().out.splitlines()]
    assert [r["paper_key"] for r in rows] == ["W9"]
    lit.main(["cards", "--basis", "note_cites", "--links", "--link-target", "n-abc"])
    assert "-- 1 card(s)" in capsys.readouterr().out
    lit.main(["cards", "--text", "residue", "--min-conf", "0.95"])
    assert "-- 0 card(s)" in capsys.readouterr().out


def test_build_public_cards(tmp_path, monkeypatch):
    src = Path(__file__).resolve().parent.parent / "work" / "corpus" / "build_public.py"
    spec = importlib.util.spec_from_file_location("bp_fixture", src)
    bp = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bp)
    corp = tmp_path / "corpus"; (tmp_path / "result-cards").mkdir(); corp.mkdir()
    (tmp_path / "result-cards" / "cards.jsonl").write_text("\n".join(json.dumps(c) for c in CARDS))
    (corp / "INDEX.jsonl").write_text("\n".join(json.dumps(r) for r in RECS))
    (corp / "graph.tsv").write_text("from\tto\trelation\nW2\tW1\tcites\n")
    monkeypatch.setattr(bp, "HERE", corp)
    bp.main()
    pub = {json.loads(l)["key"]: json.loads(l) for l in io.StringIO(pathlib.Path(corp / "index_public.jsonl").read_text())}
    assert len(pub["W1"]["cards"]) == 5 and pub["W3"]["cards"] == []
    rows = [l.split("\t") for l in pathlib.Path(corp / "papers.tsv").read_text().splitlines()]
    assert rows[0][-1] == "n_cards" and {r[1]: r[-1] for r in rows[1:]}["W1"] == "5"


COV = {"label": "partial", "level": "lean", "targets": ["Foo.bar"], "gap": "only under a named hypothesis"}


def test_coverage_filter_and_line(tmp_path, monkeypatch, capsys):
    p = tmp_path / "cards.jsonl"
    p.write_text("\n".join(json.dumps(c) for c in [card("W1", "Thm 1", coverage=COV), card("W1", "Thm 2")]))
    monkeypatch.setenv("PRINCIPIA_CARDS", str(p))
    cards._CACHE.clear()
    assert "coverage partial (lean)" in cards.card_line(card("W1", "Thm 1", coverage=COV))
    assert "coverage" not in cards.card_line(card("W1", "Thm 2"))
    for flag, n in (("partial", 1), ("any", 1), ("none", 1), ("direct", 0)):
        lit.main(["cards", "--coverage", flag])
        assert f"-- {n} card(s)" in capsys.readouterr().out, flag
    lit.main(["cards", "--coverage", "partial"])
    assert "coverage: partial (lean: Foo.bar) only under" in capsys.readouterr().out


VALIDATE = Path(__file__).resolve().parent.parent / "work" / "result-cards" / "validate.py"


def _validate(path):
    import subprocess, sys
    return subprocess.run([sys.executable, "-I", str(VALIDATE), str(path)], capture_output=True, text=True)


def test_repo_cards_validate_against_schema():
    # the shipped cards (incl. the coverage worked example) must pass the schema
    r = _validate(VALIDATE.parent / "cards.jsonl")
    assert r.returncode == 0, r.stdout[-2000:]


@pytest.mark.parametrize("cov,ok", [
    (COV, True),
    (dict(COV, label="proved"), False),          # not one of the five labels
    ({k: v for k, v in COV.items() if k != "gap"}, False),  # gap is required
    (dict(COV, level="paper"), False),
    (dict(COV, extra=1), False),
])
def test_coverage_schema(tmp_path, cov, ok):
    c = json.loads(VALIDATE.parent.joinpath("cards.jsonl").read_text().splitlines()[0])
    c["coverage"] = cov
    p = tmp_path / "c.jsonl"
    p.write_text(json.dumps(c))
    assert (_validate(p).returncode == 0) is ok
