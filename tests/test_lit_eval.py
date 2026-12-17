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
    assert 40 <= len(qs) <= 80
    assert {q["source_scope"] for q in qs} >= {"corpus", "local", "aac", "stacks"}
    assert all(isinstance(q["expect"], list) for q in qs)
