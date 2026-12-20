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
    card_lane.reset()
    monkeypatch.setattr(card_lane, "MIN_BM", 0.0)  # the 4-card fixture has no real idf; the real floor is tested by the eval rows
    yield
    cards._CACHE.clear()
    card_lane.reset()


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


def test_scan_with_garbled_statements_is_not_covered():
    """Terras 1976 got 11 OCR-garbled statements from the extractor (f286281c, 19 Dec) and left the full-weight card lane:
    prior:dfe2dba7c4 fell from rank 1 to a miss. Sander 1990 / Kontorovich-Sinai 2002 (fair scans, readable statements) must
    stay covered: a full-weight card on top pushed them over Krasikov-Lagarias and Kurtz (prior:ca791bf067, b4b0817129)."""
    vocab = {"the", "number", "integers", "that", "reach", "under", "map", "for", "every", "there", "exists", "such"}
    df = lambda w: 1000 if w in vocab else 0  # noqa: E731
    garbled = [{"text": "Remainder representation Xo X t Iiin hF er encoding vectors Tnu Si Iiin hF"}]
    readable = [{"text": "For every integer there exists such that the map reach under the number of integers"}]
    assert not card_lane.covered({"key": "t", "statements": garbled}, {}, df)
    assert card_lane.covered({"key": "s", "statements": readable}, {}, df)
    assert card_lane.covered({"key": "t2", "statements": garbled}, {})  # no vocabulary: no evidence of garbling
    assert card_lane.covered({"key": "a", "abstract": "We show", "statements": garbled}, {}, df)
    assert not card_lane.covered({"key": "n"}, {}, df)


def test_erd_twin_pages_are_not_claim_evidence():
    """erd library pages twin corpus papers; in the project lane their text hit was resolved to the paper and added to its score,
    lifting Simons-de Weger, Bernstein 1994 and Terras over the right answer (prior:cdb0e921c4, 6fc933b158, 2c06b254c6)."""
    from principia import corpus
    assert "erd" not in corpus.lane_sources("project")
    assert "erd" not in corpus.lane_sources("lit-canon")
    assert "atlas" in corpus.lane_sources("project") and "corpus" in corpus.lane_sources("lit")


def test_short_decimal_prefixes_cover_rounding():
    """n-99feebbf04 wrote 0.94996; edwinhou's n-60d84439a0 wrote 0.9499555..., whose rounding it is. The 7-digit prefix probe
    never found it (digits 94996 only reach 7 with 7 digits) and the note was not even a candidate (#354)."""
    assert ip.short_decimal_prefixes("94996") == ["94996", "94995"]
    assert ip.short_decimal_prefixes("9499555272") == ["9499555"]
    assert ip.short_decimal_prefixes("949956") == []   # 6 digits: not a rounded form
    assert ip.short_decimal_prefixes("63093", ["63093", "949956"]) == []  # a longer decimal anchors the note: prior:5482a072d9


def test_cited_tiebreak_orders_a_tie_by_inlinks(request):
    """A family of notes with the same decimals scores within a point; the note the others link to is the one that stated it."""
    import sqlite3
    db = sqlite3.connect(":memory:")
    request.addfinalizer(db.close)
    db.execute("CREATE TABLE links(src TEXT, dst TEXT)")
    db.executemany("INSERT INTO links VALUES(?,?)", [(f"notes:n-x{i}", "notes:n-b") for i in range(20)])

    class Ix:
        pass

    ix = Ix()
    ix.db = db
    rows = [dict(id="n-a", score=26.0), dict(id="n-b", score=25.4), dict(id="n-c", score=9.0)]
    out = ip.cited_tiebreak(ix, rows)
    assert [r["id"] for r in out] == ["n-b", "n-a", "n-c"]       # cited note over the tie; the weak match stays last
    assert ip.cited_tiebreak(ix, []) == []


def test_synonym_expansion_for_steiner_wording(cf, monkeypatch):
    """'rises in one block and then falls in one block' is Steiner's 'one run of ascending steps ... one run of descending steps'."""
    claim = "Besides 1 2 4 there is no cycle that rises in one block and then falls in one block."
    assert "ascending" in card_lane.expand(["rises", "falls", "block"])
    assert card_lane.expand(["block", "census"]) == ["block", "census"]   # one group alone is common words
    monkeypatch.setenv("PRINCIPIA_PRIOR_ROSETTA", "cards")
    hits = card_lane.search(claim)
    assert hits and hits[0][0]["paper_key"] == "WS"
