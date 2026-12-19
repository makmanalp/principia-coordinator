"""#378: record/replay of live-source answers and the offline `lit all` fusion eval (tools/lit_eval.py --all-offline)."""

import argparse
import importlib.util
from pathlib import Path

from principia import flags, litsrc

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location(
    "lit_eval", ROOT / "tools" / "lit_eval.py"
)
le = importlib.util.module_from_spec(spec)
spec.loader.exec_module(le)


def _boom(*a, **k):
    raise AssertionError("network used")


def test_record_then_replay_a_live_source(tmp_path, monkeypatch):
    fx = str(tmp_path / "fx.jsonl")
    src = litsrc.get("arxiv")
    hits = [{"title": f"T{i}", "source": "arxiv"} for i in range(5)]
    monkeypatch.setattr(src, "fetch_hits", lambda q, n, opts, refresh: hits)
    monkeypatch.setenv("PRINCIPIA_LIT_RECORD", fx)
    assert src.search("collatz density", 5).items == hits
    monkeypatch.delenv("PRINCIPIA_LIT_RECORD")
    monkeypatch.setattr(src, "fetch_hits", _boom)  # replay never reaches the source
    monkeypatch.setenv("PRINCIPIA_LIT_REPLAY", fx)
    r = src.search("collatz density", 3)
    assert r.items == hits[:3]  # the recorded answer, cut to n
    miss = src.search("something never recorded", 3)
    assert (
        miss.items is None and miss.code == "not-cached"
    )  # a skipped source, not a crash or a network call


def test_replay_leaves_local_sources_alone(tmp_path, monkeypatch):
    fx = tmp_path / "fx.jsonl"
    fx.write_text("")
    monkeypatch.setenv("PRINCIPIA_LIT_REPLAY", str(fx))
    local = [s for s in litsrc.all() if s.kind != "live"][0]
    assert local._replayed("q", 3) is None


def test_all_queries_file_shape():
    qs = le.load_queries(str(ROOT / "tests" / "eval" / "lit_all_queries.jsonl"))
    assert len(qs) >= 50 and all(q["source_scope"] == "all" and q["expect"] for q in qs)
    assert len({q["id"] for q in qs}) == len(qs)
    judged = {
        j["query"]
        for j in le.load_judged(str(ROOT / "tests" / "eval" / "lit_judged.jsonl"))
        if j["source_scope"] == "all"
    }
    assert judged <= {
        q["query"] for q in qs
    }  # every judged `all` query is in the offline set


def test_run_all_eval_reports_both_orders(tmp_path, monkeypatch, capsys):
    fx = tmp_path / "fx.jsonl"
    fx.write_text("")
    seen = []

    def fake(q, n, runner=None, cover=0):
        order = flags.get("PRINCIPIA_LIT_FUSION")
        seen.append((order, flags.get("PRINCIPIA_LIT_REPLAY"), q["args"]))
        return dict(q, rank=1 if order == "fit" else 3, error=None)

    monkeypatch.setattr(le, "run_query", fake)
    monkeypatch.setattr(
        le, "judged_report", lambda rows, n, runner=None, extra=(): None
    )
    for k in ("PRINCIPIA_LIT_FUSION", "PRINCIPIA_LIT_REPLAY", "PRINCIPIA_LIT_RECORD"):
        monkeypatch.setenv(k, "")  # registers the restore; the eval overrides them
    a = argparse.Namespace(
        fixture=str(fx),
        all_queries=str(ROOT / "tests" / "eval" / "lit_all_queries.jsonl"),
        public=False,
        all_record=False,
        fusion="both",
        judged="",
        n=10,
        jobs=1,
        out=str(tmp_path / "o.json"),
    )
    assert le.run_all_eval(a) == 0
    out = capsys.readouterr().out
    assert {o for o, _, _ in seen} == {"rrf", "fit"} and all(
        r == str(fx) and "--no-enrich" in ar for _, r, ar in seen
    )
    lines = [ln.split() for ln in out.splitlines() if ln.startswith(("rrf", "fit"))]
    assert (
        [ln[0] for ln in lines] == ["rrf", "fit"]
        and lines[1][3] == "1.00"
        and lines[0][3] == "0.00"
    )  # hit@1: fit 1, rrf 0


def test_run_all_eval_without_fixture_says_so(tmp_path, capsys):
    a = argparse.Namespace(
        fixture=str(tmp_path / "none.jsonl"),
        all_queries=str(ROOT / "tests" / "eval" / "lit_all_queries.jsonl"),
        public=False,
        all_record=False,
        fusion="both",
        judged="",
        n=10,
        jobs=1,
        out=None,
    )
    assert le.run_all_eval(a) == 2 and "--all-record" in capsys.readouterr().err
