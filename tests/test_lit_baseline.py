"""The eval gate ("no eval row may drop"): stable row ids, baseline comparison, and the shape of tests/eval/lit_baseline.json."""
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("lit_eval", ROOT / "tools" / "lit_eval.py")
le = importlib.util.module_from_spec(spec)
spec.loader.exec_module(le)


def row(q, rank, scope="corpus", **kw):
    return dict(query=q, source_scope=scope, expect=["x"], rank=rank, **kw)


def test_row_id_is_stable_and_not_positional():
    a, b = dict(query="alpha", source_scope="corpus"), dict(query="beta", source_scope="local")
    assert le.row_id(a) == le.row_id(dict(a)) and le.row_id(a) != le.row_id(b)
    assert le.row_id(a).startswith("corpus:")
    assert le.row_id(dict(a, args=["--kind", "statement"])) != le.row_id(a)  # same query, different args = another row
    assert le.row_id(dict(a, expect=["changed"], note="edited")) == le.row_id(a)  # editing the expectation keeps the row
    res = [row("alpha", 1, id=le.row_id(a)), row("beta", 2, scope="local", id=le.row_id(b))]
    base = {r["id"]: le.baseline_entry(r) for r in res}
    cmp = le.compare(list(reversed(res)), base)  # order of rows is irrelevant
    assert not cmp["regressed"] and not cmp["improved"] and not cmp["new"]


def test_repeated_query_gets_distinct_ids(tmp_path):
    qf = tmp_path / "q.jsonl"
    qf.write_text("\n".join(json.dumps(dict(query="same", source_scope="prior", expect=[e])) for e in ("a", "b")) + "\n")
    ids = [q["id"] for q in le.load_queries(qf)]
    assert len(set(ids)) == 2 and ids[1] == ids[0] + "#2"


def test_regression_detected_and_improvement_reported(capsys):
    base = {"s:1": {"rank": 1}, "s:2": {"rank": 3}, "s:3": {"rank": 0}, "s:4": {"rank": 2}}
    res = [row("a", 0, id="s:1"), row("b", 5, id="s:2"), row("c", 2, id="s:3"), row("d", 1, id="s:4"), row("e", 1, id="s:9")]
    cmp = le.compare(res, base)
    assert [x[0] for x in cmp["regressed"]] == ["s:1", "s:2"]  # pass -> miss, and rank 3 -> 5
    assert [x[0] for x in cmp["improved"]] == ["s:3", "s:4"]  # miss -> pass, and rank 2 -> 1
    assert [x[0] for x in cmp["new"]] == ["s:9"]
    assert le.report_check(cmp) == 1
    out = capsys.readouterr().out
    assert "REGRESSED s:1" in out and "IMPROVED s:3" in out and "NEW" in out


def test_tolerance_and_equal_ranks():
    base = {"s:1": {"rank": 2}}
    assert not le.compare([row("a", 3, id="s:1")], base, tolerance=1)["regressed"]
    assert le.compare([row("a", 4, id="s:1")], base, tolerance=1)["regressed"]
    cmp = le.compare([row("a", 2, id="s:1")], base)
    assert not cmp["regressed"] and not cmp["improved"]
    assert le.report_check(cmp) == 0


def test_errors_are_unmeasured_not_regressions():
    base = {"s:1": {"rank": 1}, "s:2": {"rank": None}, "s:3": {"rank": 1}}
    res = [row("a", 0, id="s:1", error="no JSON"), row("b", 1, id="s:2"), row("c", 1, id="s:3")]
    cmp = le.compare(res, base)
    assert not cmp["regressed"] and len(cmp["unmeasured"]) == 2
    assert le.baseline_entry(res[0])["rank"] is None


def test_subset_run_counts_skipped():
    cmp = le.compare([row("a", 1, id="s:1")], {"s:1": {"rank": 1}, "s:2": {"rank": 1}})
    assert cmp["skipped"] == 1


def test_write_and_load_baseline_roundtrip(tmp_path):
    p = tmp_path / "b.json"
    res = [row("a", 1, id="s:2"), row("b", 0, id="s:1")]
    le.write_baseline(p, res, 10)
    assert le.load_baseline(p) == {"s:1": {"rank": 0, "scope": "corpus", "query": "b"}, "s:2": {"rank": 1, "scope": "corpus", "query": "a"}}


def test_main_check_exit_code(tmp_path, monkeypatch):
    """--check end to end with a fake runner: exit 1 on a drop, 0 when stable."""
    qf = tmp_path / "q.jsonl"
    qf.write_text(json.dumps(dict(query="alpha", source_scope="corpus", expect=["hit"])) + "\n")
    q = le.load_queries(qf)[0]
    assert q["id"] == le.row_id(q)
    bl = tmp_path / "b.json"
    bl.write_text(json.dumps(dict(n=10, rows={le.row_id(q): dict(rank=1)})))
    out = str(tmp_path / "o.json")
    monkeypatch.setattr(le, "run_query", lambda q, n, runner=None, cover=0: dict(q, rank=1))
    args = ["--queries", str(qf), "--baseline", str(bl), "--check", "--out", out]
    assert le.main(args) == 0
    monkeypatch.setattr(le, "run_query", lambda q, n, runner=None, cover=0: dict(q, rank=0))
    assert le.main(args) == 1
    assert le.main(args + ["--update-baseline", "--scope", "corpus"]) == 2  # no baseline from a subset


def test_committed_baseline_matches_the_query_file():
    qs = le.load_queries(ROOT / "tests" / "eval" / "lit_queries.jsonl")
    ids = [q["id"] for q in qs]
    assert len(set(ids)) == len(ids)
    base = le.load_baseline(ROOT / "tests" / "eval" / "lit_baseline.json")
    stale = set(base) - set(ids)
    assert not stale, f"baseline rows with no query line (rerun tools/lit_eval.py --update-baseline): {sorted(stale)[:3]}"
