"""card_lane (#354): result-card claims stand in for papers with no abstract or statements; keep_close notes cutoff."""
import json

import pytest

from principia import card_lane, cards, internal_prior as ip


def card(key, rid, claim, **kw):
    c = {"paper_key": key, "result_id": rid, "kind": "theorem", "map": "T", "objects": [], "quantifier": "structural",
         "claim": claim, "constants": [], "conditional_on": None, "refereed": True, "world_blind": "unknown",
         "world_blind_reason": "", "rosetta_terms": [], "project_links": [], "confidence": 0.9, "map_note": "",
         "statement_source": "fulltext", "ocr_quality": "good"}
    c.update(kw)
    return c


@pytest.fixture
def cf(tmp_path, monkeypatch):
    cs = [card("WT", "Thm 1.2", "Two positive integers have the same length-k parity vector exactly when they are congruent mod 2^k."),
          card("WT", "Thm 1.17", "The density of integers with stopping time above k decreases to zero, so almost every integer has a finite stopping time.",
               rosetta_terms=["Terras stopping time"]),
          card("WS", "Thm", "A nontrivial cycle cannot consist of a single increasing run followed by a single decreasing run."),
          card("WX", "Thm", "Every Lucas sequence has a primitive divisor beyond the twelfth term.")]
    p = tmp_path / "cards.jsonl"
    p.write_text("\n".join(json.dumps(c) for c in cs))
    monkeypatch.setenv("PRINCIPIA_CARDS", str(p))
    cards._CACHE.clear()
    card_lane._CACHE.clear()
    monkeypatch.setattr(card_lane, "MIN_BM", 0.0)  # the 4-card fixture has no real idf; the real floor is tested by the eval rows
    yield
    cards._CACHE.clear()
    card_lane._CACHE.clear()


def test_parity_vector_claim_finds_terras_card(cf):
    hits = card_lane.search("The first k parities of the orbit of n depend only on n mod 2^k, and every parity pattern occurs exactly once.")
    assert hits and hits[0][0]["paper_key"] == "WT" and hits[0][0]["result_id"] == "Thm 1.2"


def test_one_run_cycle_claim_finds_steiner_card(cf):
    hits = card_lane.search("No nontrivial cycle consists of one increasing run followed by one decreasing run.")
    assert hits[0][0]["paper_key"] == "WS"


def test_plain_words_for_stopping_time(cf):
    """'some iterate drops below n' is Terras's stopping time (Rosetta): the plain-words claim meets the classic card."""
    hits = card_lane.search("For almost every n (natural density one), some iterate of the 3x+1 map drops below n.")
    assert any(c["result_id"] == "Thm 1.17" for c, _, _ in hits)


def test_unrelated_claim_matches_nothing(cf, monkeypatch):
    monkeypatch.setattr(card_lane, "MIN_BM", 8.0)
    assert card_lane.search("Every compact Hausdorff space admits a continuous partition of unity.") == []


def test_keep_close_cutoff():
    rows = [dict(score=s) for s in (26.8, 26.1, 26.0, 25.8, 25.8, 25.6, 25.4, 9.0, 3.0)]
    assert len(ip.keep_close(rows, 5)) == 7          # the near-tie family, not the tail
    assert len(ip.keep_close(rows[:3], 5)) == 3      # never invents rows
    assert len(ip.keep_close([dict(score=10.0)] + [dict(score=1.0)] * 9, 5)) == 5   # a lone strong hit does not flood
    assert len(ip.keep_close([dict(score=5.0)] * 40, 5)) == 20  # capped
    assert ip.keep_close([], 5) == []
