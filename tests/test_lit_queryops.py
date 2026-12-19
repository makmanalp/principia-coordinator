"""Our query operators are stripped before a live source sees them (#305), and the Lean-intent route of `lit all`."""
import pytest
from principia import intent, lit, unified as U

OPS = '"stopping time" -lean title:Terras author:Lagarias collatz'
LIVE = [s for s in lit.SOURCES if s not in lit.LOCAL_QUERY and s not in lit.KEYS and s not in ("loogle", "gh", "tc", "axiom", "ghrepo", "arxiv", "cites", "refs")]


@pytest.fixture
def seen(monkeypatch, tmp_path):
    """Every source function replaced by a recorder; returns {source: [query it was called with]}."""
    monkeypatch.setattr(lit, "CACHE", tmp_path / "c")
    calls = {}

    def mk(name):
        def fn(q, n, o):
            calls.setdefault(name, []).append(q)
            return [{"source": name, "title": "Terras on stopping time", "snippet": "a lean file", "url": "u"},
                    {"source": name, "title": "Plain collatz paper", "snippet": "", "url": "v"}]
        return fn
    monkeypatch.setattr(lit, "SOURCES", {k: mk(k) for k in lit.SOURCES})
    monkeypatch.setattr(lit, "_se_backoff_check", lambda: None)
    return calls


@pytest.mark.parametrize("source", LIVE)
def test_operators_do_not_reach_a_live_source(source, seen):
    out = lit.search(source, OPS, 5)
    assert set(seen[source][0].split()) == {"collatz", "Terras", "Lagarias", "stopping", "time"}
    assert not any(c in seen[source][0] for c in '"-:')
    assert [h["title"] for h in out] == ["Plain collatz paper"]  # -lean dropped the hit that says lean


def test_arxiv_keeps_phrases_but_not_exclusions(seen):
    lit.search("arxiv", OPS, 5)
    q = seen["arxiv"][0]
    assert '"stopping time"' in q and "-lean" not in q and "title:" not in q and "author:" not in q


@pytest.mark.parametrize("source", ["tc", "axiom", "ghrepo"])
def test_github_sources_keep_phrases_and_minus(source, seen):
    out = lit.search(source, OPS, 5)
    q = seen[source][0]
    assert '"stopping time"' in q and "-lean" in q and "title:" not in q and "Terras" in q
    assert len(out) == 2  # GitHub applies -lean itself


def test_loogle_gets_its_own_syntax_untouched(seen):
    lit.search("loogle", '"succ_le" -x', 5)
    assert seen["loogle"] == ['"succ_le" -x']


@pytest.mark.parametrize("q", ["collatz stopping time", "p-adic 3x-1 cycles", "3x+1 -5 foo:bar"])
def test_queries_without_operators_are_unchanged(q, seen):
    lit.search("zbmath", q, 5)
    assert seen["zbmath"] == [q]


def test_filter_words_are_not_sent(seen):
    lit.search("crossref", "collatz year:1976 source:stacks kind:formal", 5)
    assert seen["crossref"] == ["collatz"]


def test_operator_only_query_falls_back_to_the_text(seen):
    lit.search("crossref", "-lean", 5)
    assert seen["crossref"] == ["-lean"]


def test_cache_key_is_the_stripped_query(seen):
    lit.search("zbmath", 'cycles "collatz"', 5)
    lit.search("zbmath", "cycles collatz", 5)
    assert len(seen["zbmath"]) == 1  # the second call was a cache hit


@pytest.mark.parametrize("q,lean", [("Nat.succ_le_of_lt", True), ("collatz_step_even lemma", True),
                                    ("theorem about stopping times in Lean", True), ("Mathlib Nat.Prime", True),
                                    ("Collatz stopping time lemma", False), ("p-adic 3x+1 theorem", False)])
def test_lean_intent_routes(q, lean):
    assert lit.lean_intent(q) is lean and (intent.classify(q) == "lean") is lean


def test_lean_route_boosts_formal_records_in_fusion():
    local = [{"id": "n1", "kind": "work", "score": 90.0}, {"id": "f1", "kind": "formal", "score": 80.0}]
    live = [{"id": "p1", "source": "arxiv", "score": 85.0, "trust": "preprint"},
            {"id": "d1", "source": "loogle", "kind": "formal", "score": 85.0, "trust": ""}]
    plain = [h["id"] for h in U.rank_fusion(local, live)]
    lean = [h["id"] for h in U.rank_fusion(local, live, lean=True)]
    assert plain.index("n1") < plain.index("f1")
    assert lean[:2] == ["d1", "f1"] and lean.index("n1") > lean.index("f1")
