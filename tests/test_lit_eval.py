"""tools/lit_eval.py scoring, parsing and the shape of tests/eval/lit_queries.jsonl (no ./p calls)."""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("lit_eval", ROOT / "tools" / "lit_eval.py")
le = importlib.util.module_from_spec(spec)
spec.loader.exec_module(le)


def test_parse_hits_shapes():
    assert le.parse_hits('corpus: building index\n{"hits": [{"title": "A"}], "notes": []}\n') == [{"title": "A"}]
    assert le.parse_hits('[{"id": "x"}]') == [{"id": "x"}]
    assert le.parse_hits("no json here") is None
    assert le.parse_hits('{"query": "q"}') is None


def test_rank_and_summary():
    hits = [{"title": "Foo 1999"}, {"id": "stacks:09C9", "title": "09C9 proetale"}, {"snippet": "Terras", "title": "zzz"}]
    assert le.first_rank(hits, ["09c9"]) == 2
    assert le.first_rank(hits, ["terras"]) == 0  # snippets do not count
    assert le.first_rank(hits, ["foo 1999"], n=1) == 1
    res = [dict(source_scope="a", rank=1), dict(source_scope="a", rank=0), dict(source_scope="a", rank=4, error=None)]
    s = le.summarize(res)["a"]
    assert s["n"] == 3 and s["hit@1"] == 0.333 and s["hit@5"] == 0.667 and s["mrr"] == round((1 + 0.25) / 3, 3)


def test_run_query_failure_is_a_miss():
    class R:
        stdout, stderr = "", "boom"
    r = le.run_query(dict(query="q", source_scope="corpus", expect=["x"]), 5, runner=lambda *a, **k: R())
    assert r["rank"] == 0 and "no JSON" in r["error"]


def test_query_file_wellformed():
    qs = le.load_queries(ROOT / "tests" / "eval" / "lit_queries.jsonl")
    assert 90 <= len(qs) <= 200
    assert all(q.get("why") for q in qs[52:])  # every query added after the first 52 says what it guards against
    assert {q["source_scope"] for q in qs} >= {"corpus", "local", "aac", "stacks", "prior"}
    from collections import Counter
    halves = Counter((q.get("group"), le.half_of(q["query"])) for q in qs if q.get("group"))
    assert all(halves[(g, "A")] and halves[(g, "B")] for g, _ in halves), "every group has queries in both halves"
    assert all(isinstance(q["expect"], list) for q in qs)


def test_violation_checks():
    hits = [{"id": "x:1", "title": "Crank (2020) proof", "kind": "work"}, {"id": "x:2", "title": "Tao 2022", "kind": "work"}]
    assert le.violation({"expect": ["tao"], "avoid": ["crank"]}, hits, 2).startswith("'crank' ranks 1")
    assert le.violation({"expect": ["crank"], "avoid": ["tao"]}, hits, 1) == ""  # below the right answer: fine
    assert le.violation({"expect": [], "avoid": ["tao"]}, hits, 1)  # no expect: must not appear at all
    assert le.violation({"all_match": {"kind": "work"}}, hits, 1) == ""
    assert "kind" in le.violation({"all_match": {"kind": "statement"}}, hits, 1)
    assert le.violation({"max_count": {"x:1|crank": 1}}, hits, 1) == ""  # one hit holds either
    assert le.violation({"max_count": {"x:": 1}}, hits, 1)
    q = dict(query="q", source_scope="local", expect=[], all_match={"kind": "work"}, args=["--kind", "work"])

    class R:
        stdout = '{"hits": [{"id": "a", "kind": "work"}]}'
    assert le.run_query(q, 10, runner=lambda cmd, **k: R)["rank"] == 1


def test_prior_scope_and_no_flag():
    q = dict(query="We prove it.", source_scope="prior", expect=["tao"], no_flag={"flag": "claims full proof", "top": 2})
    seen = {}

    class R:
        stdout = '{"claims": [], "hits": [{"title": "Tao 2022", "red_flags": []}, {"title": "Crank", "red_flags": ["claims full proof"]}], "notes": [{"id": "n-1"}]}'

    def run(cmd, **k):
        seen["cmd"] = cmd
        return R
    r = le.run_query(q, 10, runner=run)
    assert seen["cmd"][1:3] == ["prior", "We prove it."] and "--no-refresh" in seen["cmd"]
    assert r["rank"] == 0 and "claims full proof" in r["violation"]
    r = le.run_query(dict(q, no_flag={"flag": "claims full proof", "top": 1}), 10, runner=run)
    assert r["rank"] == 1
    r = le.run_query(dict(query="n-2", source_scope="prior", target="notes", expect=["n-1"]), 10, runner=run)
    assert r["rank"] == 1


def test_min_score_and_max_rank_checks():
    """backlog #316: prior rows can demand that the right paper tops the list (max_rank) and reaches the sweep's --min-score."""
    hits = [{"title": "Other 2020", "score": 40.0}, {"title": "Leen 2026", "score": 25.0}]
    q = dict(query="n-x", source_scope="prior", expect=["leen"], min_score=30)
    assert le.violation(q, hits, 2).startswith("right hit scores 25.0")
    assert not le.violation(dict(q, min_score=20), hits, 2)
    assert le.violation(dict(q, min_score=20, max_rank=1), hits, 2).startswith("right hit ranks 2")
    assert not le.violation(dict(q, min_score=30, max_rank=1), [dict(hits[1], score=32.0)], 1)
    assert le.violation(dict(query="n-x", source_scope="prior", expect=["leen"]), [{"title": "Leen 2026"}], 1) == ""  # no min_score asked
    assert le.violation(q, [{"title": "Leen 2026"}], 1)  # asked, but the hit has no score
