"""Intent layer and rank fusion (#290): id queries hit the id map only, Lean-intent routing, RRF for lit all, comma decimals."""
import pytest

from principia import intent, numtok, unified as U
from principia.litsrc.base import record


@pytest.mark.parametrize("q,want", [
    ("arXiv:1909.03562", "id"), ("doi:10.1080/00029890.1985.11971528", "id"), ("n-0123456789", "id"),
    ("m-0123456789ab", "id"), ("lean:Nat.succ_le", "id"),
    ("Nat.succ_le_of_lt", "lean"), ("collatz_step_even", "lean"), ("CollatzConjecture", "lean"),
    ("collatz conjecture lean 4 formalization", "lean"), ("mathlib orbit lemma", "lean"), ("theorem foo : x = y := by simp", "lean"),
    ("stopping time of the collatz map", "topic"),
    ("LaDue Collatz pairs triples", "topic"), ("DeWeger McKay cycles", "topic"),  # surnames are not CamelCase identifiers ("see Lemma 5.2 in Terras 1976", "topic"), ("e.g. 3x+1 and etc.", "topic"),
    ("proof of the Collatz conjecture", "claim"), ('"stopping time" -lean', "topic"),
])
def test_classify(q, want):
    assert intent.classify(q) == want, q


def _rec(src, nid, kind, sub, title, text="", **kw):
    return record(src, nid, kind, sub, trust="refereed", title=title, text=text, date="2020", **kw)


@pytest.fixture
def ix(tmp_path, monkeypatch):
    p = tmp_path / "u.sqlite"
    monkeypatch.setenv("PRINCIPIA_UNIFIED_DB", str(p))
    b = U.Builder(p, log=lambda m: None)
    paper = _rec("corpus", "T1", "work", "paper", "Terence Tao (2022) Almost all Collatz orbits", "Collatz step orbit.")
    paper["ids"] = {"arxiv": ["1909.03562"]}
    memo = _rec("notes", "n-0123456789", "internal", "note", "Memo on Tao", "We cite arXiv:1909.03562 on the collatz step.",
                local_only=True)
    memo["mentions"] = {"arxiv": ["1909.03562"]}
    memo["ids"] = {"principia": ["n-0123456789"]}
    decl = _rec("fc", "step", "formal", "decl", "Collatz.step_even", "theorem step even : collatz step of even n halves", local_only=True)
    paper2 = _rec("corpus", "P2", "work", "paper", "Collatz step even odd orbit survey", "the collatz step on even and odd integers, "
                  "step even step even")
    for r in (paper, memo, decl, paper2):
        b.insert(r)
    b.stats = b.regroup()
    b.close()
    i = U.Index(p)
    yield i
    i.close()


def test_id_query_returns_the_holder_and_not_memos_that_mention_it(ix):
    """arXiv:1909.03562 listed Tao first and then three memos citing it (backlog #290)."""
    hits, ran, hidden, hint = U.local_search("arXiv:1909.03562", 8, path=ix.path)
    assert [h["id"] for h in hits] == ["corpus:T1"]
    assert "mention" in hint
    # an id nobody holds still shows who mentions it
    hits, *_ = U.local_search("arXiv:2001.00001", 8, path=ix.path)
    assert hits == []


def test_lean_intent_boosts_formal_records(ix):
    plain = [h["id"] for h in ix.search("collatz step even", 4)]
    lean = [h["id"] for h in ix.search("Collatz.step_even", 4)]
    assert lean[0] == "fc:step"
    assert plain  # unchanged path still answers


def test_rank_fusion_interleaves_by_rank_not_by_score():
    local = [{"id": "l1", "score": 90.0}, {"id": "l2", "score": 80.0}, {"id": "l3", "score": 70.0}]
    live = [{"id": "a1", "source": "arxiv", "score": 85.0, "trust": "preprint"}, {"id": "a2", "source": "arxiv", "score": 60.0},
            {"id": "z1", "source": "zbmath", "score": 0, "trust": "refereed"}]
    out = [h["id"] for h in U.rank_fusion(local, live)]
    assert out[0] == "l1" and out.index("a1") < out.index("l3") and out[-1] == "z1"  # no shared word goes last
    assert all("fused" in h for h in local + live)


def test_rank_fusion_gate_keeps_a_weak_first_hit_below_a_strong_local_one():
    """The break (#305): the first hit of each live/local source shares one word with the query and used to outrank the
    third-ranked, strongly matching local record."""
    local = [{"id": "l1", "score": 90.0}, {"id": "l2", "score": 80.0}, {"id": "l3", "score": 70.0}]
    weak = [{"id": "w1", "source": "oam", "score": 6.0}, {"id": "w2", "source": "lts", "score": 5.0}]
    assert [h["id"] for h in U.rank_fusion(local, weak)] == ["l1", "l2", "l3", "w1", "w2"]
    old = U.RRF_REL
    try:
        U.RRF_REL = 0  # plain RRF: both weak first hits jump the queue (the behaviour the gate replaced)
        assert [h["id"] for h in U.rank_fusion([dict(h) for h in local], [dict(h) for h in weak])].index("w1") < 3
    finally:
        U.RRF_REL = old


def test_merge_live_keeps_local_score_and_orders_by_fusion(ix):
    local = ix.search("collatz step", 3)
    live = [{"source": "arxiv", "title": "A collatz step paper", "abstract": "", "snippet": ""}]
    out = U.merge_live("collatz step", local, live, path=ix.path)
    assert out[0]["id"] == local[0]["id"] and any(h.get("live") for h in out)


@pytest.mark.parametrize("t,toks", [("x^0,84", ["n0p84"]), ("c = 0,9499", ["n0p9499", "n0p949"]), ("0,847", ["n0p847"])])
def test_comma_decimals_are_numbers(t, toks):
    assert numtok.tokens(t) == toks == numtok.tokens(t.replace(",", "."))


@pytest.mark.parametrize("t", ["1,000", "196,609 and 2,500", "1,2,3", "a0,84", "set {3,14,15}"])
def test_commas_that_are_not_decimals(t):
    assert numtok.comma_decimals(t) == t


def test_joined_hyphen_terms_only_for_pure_hyphen_queries():
    """Adding "artinrees" to "Artin-Rees lemma Lean" pushed the expected hit from rank 1 to 4 (eval row); only pure
    hyphen queries get the joined form."""
    assert U.terms_of("Artin-Rees lemma Lean", joined=True) == U.terms_of("Artin-Rees lemma Lean")
    assert U.terms_of("pro-etale", joined=True)[-1] == "proetale"
