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
    assert 90 <= len(qs) <= 320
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
    scored = [{"id": "reservoir:q/phi7", "score": 30.3}]
    assert le.violation({"expect": [], "max_score": {"phi7": 30}}, scored, 0)  # a sweep false match at the threshold
    assert le.violation({"expect": [], "max_score": {"phi7": 31}}, scored, 0) == ""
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


# ---------------------------------------------------------------- the "what is wrong" report (#353)

class _R:
    def __init__(self, hits):
        import json
        self.stdout = json.dumps({"hits": hits})


def _runner(hits_by_fetch):
    """A runner that returns hits[:--n] like `./p lit` would."""
    def run(cmd, **k):
        n = int(cmd[cmd.index("--n") + 1])
        return _R(hits_by_fetch[:n])
    return run


def test_cover_depth_finds_answers_beyond_n_without_changing_rank():
    hits = [{"id": f"x:{i}", "title": f"T{i}"} for i in range(1, 31)]
    q = dict(query="q", source_scope="corpus", expect=["x:25"])
    r = le.run_query(q, 10, runner=_runner(hits), cover=100)
    assert r["rank"] == 0 and r["deep"] == 25  # not in the first 10 (baseline rank unchanged), found at depth 25
    assert [t["id"] for t in r["top3"]] == ["x:1", "x:2", "x:3"] and r["nhits"] == 10 and r["nhits_deep"] == 30
    assert le.run_query(q, 10, runner=_runner(hits))["deep"] == 0  # without a deeper fetch: not found at all
    near = le.run_query(dict(q, expect=["x:3"]), 10, runner=_runner(hits), cover=100)
    assert near["rank"] == 3 and near["deep"] == 3


def test_answer_stats_distribution_and_never_returned():
    rows = [dict(id=f"r{i}", source_scope="s", query=f"q{i}", expect=["a"], rank=min(d, 11) if d <= 10 else 0, deep=d, top3=[])
            for i, d in enumerate([1, 2, 3, 12, 40, 0, 0], 1)]
    rows.append(dict(id="g", source_scope="s", query="guard", expect=[], rank=1, deep=0, top3=[]))  # guards stay out
    rows.append(dict(id="e", source_scope="s", query="err", expect=["a"], rank=0, deep=0, error="boom", top3=[]))
    s = le.answer_stats(rows, 10)
    assert (s["n"], s["errors"], s["found"], s["missing"]) == (7, 1, 5, 2)
    assert s["recall@10"] == round(3 / 7, 3) and s["coverage"] == round(5 / 7, 3)
    assert s["ranks"] == dict(median=3, p75=12, p90=40, max=40)
    rep = le.build_report(rows, 10, 100)
    assert [r["id"] for r in rep["never_returned"]] == ["r6", "r7"]  # errors are unmeasured, not 'never returned'
    assert "NEVER RETURNED" in le.report_text(rep) and "recall@10" in le.report_text(rep)
    import json
    json.dumps(rep)


def test_violation_keeps_recall_but_zeroes_mrr():
    r = dict(id="v", source_scope="s", query="q", expect=["a"], rank=0, deep=2, violation="avoid ranks 1", top3=[])
    s = le.answer_stats([r], 10)
    assert s["recall@10"] == 1.0 and s["mrr"] == 0 and s["violations"] == 1


def test_guard_rows_are_reported_apart():
    ok = dict(id="g1", source_scope="prior", query="ok", expect=[], rank=1, nhits=3, top3=[])
    bad = dict(id="g2", source_scope="prior", query="Compute note", expect=[], rank=0, nhits=8, violation="'McKoy' ranks 1", top3=[dict(id="x", title="McKoy")])
    g = le.guard_stats([ok, bad, dict(id="a", source_scope="s", query="q", expect=["a"], rank=1)])
    assert (g["n"], g["passed"], g["mean_hits"]) == (2, 1, 5.5) and g["failing"][0]["violation"].startswith("'McKoy'")
    assert le.answer_stats([ok, bad], 10)["n"] == 0  # not mixed into the answer numbers


def test_rank_stats_percentiles():
    assert le.rank_stats([]) == dict(median=None, p75=None, p90=None, max=None)
    assert le.rank_stats([1, 2, 3, 4]) == dict(median=2.5, p75=3, p90=4, max=4)


def test_judged_precision_ignores_unjudged_and_file_is_wellformed():
    q = dict(relevant=["Terras (1976)"], irrelevant=["McKoy"])
    hits = [{"title": "Riho Terras (1976) A stopping time"}, {"title": "McKoy (2020) H"}, {"title": "Somebody else"}, {"title": "McKoy again"}]
    assert le.judged_precision(q, hits) == (1, 2)
    rep = le.judged_report([dict(query="q", source_scope="corpus", **q)], 10, runner=_runner(hits))
    assert rep["precision"] == round(1 / 3, 3) and rep["judged_share"] == 0.75
    rows = le.load_judged(ROOT / "tests" / "eval" / "lit_judged.jsonl")
    assert len(rows) >= 3 and all(r.get("relevant") or r.get("irrelevant") for r in rows)


def test_concept_card_checks():
    out = 'progress\n{"query": "q", "hits": [], "concepts": [{"id": "concept:a"}, {"id": "concept:b"}]}\n'
    assert le.parse_cards(out) == ["concept:a", "concept:b"]
    assert le.parse_cards('{"hits": []}') == [] and le.parse_cards("no json") == []
    cards = le.parse_cards(out)
    assert le.violation({"card": ["concept:a"]}, [], 1, cards) == ""
    assert "concept:z not shown" in le.violation({"card": ["concept:z"]}, [], 1, cards)
    assert "concept:b shown" in le.violation({"no_card": ["concept:b"]}, [], 1, cards)
    assert le.violation({"no_card": ["concept:z"]}, [], 1, cards) == ""
    assert le.violation({"card": ["concept:a"]}, [], 1) != ""  # no card shown at all
