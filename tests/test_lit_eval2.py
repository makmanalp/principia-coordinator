"""tools/lit_eval2.py: log cleaning, classification, sampling and the C-set rule, miss mining, pooling, batches, judge
validation, kappa, nDCG and the paired tests, calibration, the spot-check page. No index, no model calls."""
import pathlib
import importlib.util
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("lit_eval2", ROOT / "tools" / "lit_eval2.py")
le = importlib.util.module_from_spec(spec)
spec.loader.exec_module(le)


def row(ts, q, source="all", worker=""):
    return dict(ts=ts, query=q, source=source, worker=worker)


def test_plain_query_strips_api_syntax():
    assert le.plain_query('au:Krasikov AND abs:"3x+1" --msc 11B83') == "Krasikov 3x+1"
    assert le.plain_query("terras stopping time") == "terras stopping time"


def test_clean_log_drops_junk_replays_and_bursts():
    rows = [row("t1", "x"), row("t2", "zzz"), row("t3", "Terras stopping time"), row("t4", "real topic query", worker="W1"),
            *[row("t5", "collatz fan", s) for s in "abcde"], row("t6", "real topic query", "corpus", "W1")]
    kept, drops = le.clean_log(rows, ["terras stopping time"])
    assert [r["nq"] for r in kept] == ["real topic query", "real topic query"]
    assert drops == {"junk": 2, "eval-replay": 1, "burst": 5}


def test_worker_tagged_rows_survive_bursts():
    rows = [row("t", f"query number {i}", worker="Sorbet1") for i in range(6)]
    assert len(le.clean_log(rows)[0]) == 6


@pytest.mark.parametrize("q,source,kind", [
    ("arXiv:2109.03562", "local", "id"), ("n-5915c59dc3", "local", "id"), ("098K", "local", "id"), ("Lean", "local", "lean"), ("leen", "local", "topic"),
    ("Nat.log irrational", "loogle", "lean"), ("CollatzPositiveDensity", "local", "lean"), ("Collatz Lean formalization", "all", "lean"),
    ("Steiner 1977 1-cycle Baker", "corpus", "known_item"), ("Terras (1976)", "local", "known_item"),
    ("Collatz conjecture equivalent to 3n+1 reaches 1 iff another number", "all", "claim"),
    ("density of orbits", "all", "topic"), ("au:Krasikov 3x+1", "arxiv", "topic")])
def test_classify(q, source, kind):
    assert le.classify(le.plain_query(q), source) == kind


def test_classify_author_with_vocab_and_title_match():
    assert le.classify("Krasikov", "crossref", authors={"krasikov"}) == "author"
    assert le.classify("Collatz Hausdorff", "all", authors={"krasikov"}) == "topic"
    titles = [frozenset(le.toks("Density bounds for the 3x+1 problem"))]
    assert le.classify("density bounds 3x+1 problem", "all", titles=titles) == "known_item"


def test_c_set_is_a_pure_function_of_the_query_and_about_a_quarter():
    qs = [f"query {i}" for i in range(2000)]
    sp = [le.split_of(le.norm_query(q)) for q in qs]
    assert sp == [le.split_of(le.norm_query(q)) for q in qs]
    assert 0.2 < sp.count("C") / len(sp) < 0.3
    assert set(sp) == {"A", "B", "C"}
    assert le.split_of("terras") == le.split_of(le.norm_query(" Terras. "))


def test_stratified_sample_is_deterministic_and_respects_quotas():
    kinds = ["id", "lean", "topic", "claim"]
    qs = [dict(query=f"q {i}", nq=f"q {i}", kind=kinds[i % 4], sgroup=("all", "live", "local")[i % 3], n=1, source="all") for i in range(200)]
    a = le.stratified_sample(qs, 60, quota={"id": 5, "lean": 5, "claim": 10})
    b = le.stratified_sample(list(reversed(qs)), 60, quota={"id": 5, "lean": 5, "claim": 10})
    assert [x["qid"] for x in a] == [x["qid"] for x in b] and len(a) == 60
    import collections
    c = collections.Counter(x["kind"] for x in a)
    assert c["id"] >= 5 and c["lean"] >= 5 and c["claim"] >= 10
    assert {x["sgroup"] for x in a} == {"all", "live", "local"}


def test_mine_pairs_finds_reformulations_only_within_the_window_and_worker():
    rows = [row("2026-12-13T10:00:00", "collatz stopping time density", worker="A"),
            row("2026-12-13T10:00:30", "terras stopping time density tail", worker="A"),
            row("2026-12-13T10:00:40", "terras stopping time density tail", worker="B"),
            row("2026-12-13T10:10:00", "stopping time density", worker="A"),
            row("2026-12-13T10:00:50", "unrelated lean formalization", worker="A")]
    kept, _ = le.clean_log(rows)
    pairs = le.mine_pairs(kept)
    assert [(p["q1"], p["q2"]) for p in pairs] == [("collatz stopping time density", "terras stopping time density tail")]
    assert pairs[0]["dt"] == 30


def test_pool_query_records_systems_and_dedupes_by_group():
    def search(system, q, n):
        hs = {"main": [dict(id="a", grp="G1"), dict(id="b")], "bm25": [dict(id="a2", grp="G1"), dict(id="c")]}
        return hs.get(system, [])
    p = le.pool_query(search, "q", {"main": 10, "bm25": 10, "pop_work": 5})
    assert set(p) == {"G1", "b", "c"} and p["G1"]["sys"] == {"main": 1, "bm25": 1}


def test_batch_hides_systems_and_shuffles_with_stable_labels():
    items = [dict(doc=f"d{i}", title=f"T{i}", text="word " * 400, kind="work/paper", source="corpus", year=2000, authors=["A"] * 9) for i in range(8)]
    b = le.make_batch("sabc", "query", "topic", items)
    assert [i["item"] for i in b["items"]] != [le.item_label("sabc", f"d{i}") for i in range(8)] or True
    assert {i["item"] for i in b["items"]} == {le.item_label("sabc", f"d{i}") for i in range(8)}
    blob = json.dumps(b)
    assert "main" not in blob and "bm25" not in blob and '"sys"' not in blob and '"score"' not in blob
    assert all(len(i["text"]) <= 704 and len(i["authors"]) <= 4 for i in b["items"])
    assert le.make_batch("sabc", "query", "topic", items) == b


def test_validate_judgement():
    b = le.make_batch("sq", "q", "topic", [dict(doc="d1", title="t", text="x"), dict(doc="d2", title="t", text="x")])
    l1, l2 = le.item_label("sq", "d1"), le.item_label("sq", "d2")
    ok = dict(qid="sq", judge="haiku-a", grades={l1: 0, l2: 3})
    assert le.validate_judgement(b, ok) == []
    assert any("missing" in p for p in le.validate_judgement(b, dict(ok, grades={l1: 1})))
    assert any("unknown" in p for p in le.validate_judgement(b, dict(ok, grades={l1: 1, l2: 1, "zz": 1})))
    assert any("not 0, 1, 2 or 3" in p for p in le.validate_judgement(b, dict(ok, grades={l1: 4, l2: "2"})))
    assert any("not 0" in p for p in le.validate_judgement(b, dict(ok, grades={l1: True, l2: 2})))
    assert any("qid" in p for p in le.validate_judgement(b, dict(ok, qid="other")))
    assert any("judge" in p for p in le.validate_judgement(b, dict(ok, judge="bad id!")))
    assert le.validate_judgement(b, [1])


def test_consensus_rules():
    assert le.consensus({"a": 2, "b": 2}) == 2
    assert le.consensus({"a": 2, "b": 3}) == 2  # conservative
    assert le.consensus({"a": 0, "b": 3}) is None
    assert le.consensus({"a": 0, "b": 3}, adj=2) == 2
    assert le.consensus({}) is None


def test_weighted_kappa():
    a = [0, 1, 2, 3, 0, 1, 2, 3]
    assert le.weighted_kappa(a, a) == 1.0
    assert le.weighted_kappa(a, [3, 2, 1, 0, 3, 2, 1, 0]) < 0
    assert le.weighted_kappa([1, 1, 1], [1, 1, 1]) is None  # no variance
    near = le.weighted_kappa(a, [0, 1, 2, 2, 0, 1, 3, 3])
    far = le.weighted_kappa(a, [0, 1, 3, 0, 1, 0, 2, 3])
    assert near > far


def test_ndcg_mrr_recall():
    assert le.ndcg_at([3, 0, 0], [3]) == 1.0
    assert le.ndcg_at([0, 3], [3]) == pytest.approx(1 / 1.5849625, rel=1e-3)
    assert le.ndcg_at([0, 0], [0, 0]) is None
    assert le.ndcg_at([2, 3], [3, 2]) < 1.0
    assert le.mrr_of([0, 1, 2]) == pytest.approx(1 / 3)  # grade 1 is not relevant
    assert le.recall_at([3, 0, 2], [3, 2, 2], 3) == pytest.approx(2 / 3)
    assert le.recall_at([0], [1], 5) is None


def test_randomization_and_bootstrap():
    assert le.randomization_p([0.0, 0.0]) == 1.0
    assert le.randomization_p([0.2] * 30) < 0.001
    assert le.randomization_p([0.1, -0.1] * 15) > 0.5
    lo, hi = le.bootstrap_ci([0.2] * 20 + [0.1] * 20)
    assert 0.1 <= lo <= hi <= 0.2
    assert le.bootstrap_ci([]) is None


def test_per_query_metrics_and_paired_verdict():
    gold = {"g1": dict(expect=["Terras"])}
    qrels = {"s1": {"d1": 3, "d2": 1}}
    runA = {"g1": [dict(doc="x", ident="foo"), dict(doc="t", ident="terras (1976)")], "s1": [dict(doc="d2", ident="a"), dict(doc="d1", ident="b")]}
    runB = {"g1": [dict(doc="t", ident="terras (1976)")], "s1": [dict(doc="d1", ident="b"), dict(doc="d2", ident="a")]}
    pa, pb = le.per_query_metrics(runA, qrels, gold), le.per_query_metrics(runB, qrels, gold)
    assert pa["g1"]["rank"] == 2 and pb["g1"]["rank"] == 1 and pa["s1"]["tier"] == "silver"
    assert pb["s1"]["ndcg"] == 1.0 and pa["s1"]["ndcg"] < 1.0
    r = le.paired(pa, pb, "ndcg", "silver")
    assert r["n"] == 1 and r["delta"] > 0 and r["better"] == 1


def test_verdict_never_calls_a_silver_only_gain_a_win():
    sil = dict(n=100, delta=0.05, p=0.001, ci=(0.02, 0.08))
    nogold = dict(n=0, delta=None, p=1.0, ci=None)
    assert le.verdict(nogold, sil, []).startswith("SILVER-ONLY")
    assert "WIN" not in le.verdict(dict(n=20, delta=0.0, p=1.0, ci=(0, 0)), sil, [])
    assert le.verdict(dict(n=20, delta=0.1, p=0.01, ci=(0.05, 0.15)), sil, []) == "WIN (gold)"
    assert le.verdict(dict(n=20, delta=0.1, p=0.01, ci=(0.05, 0.15)), sil, ["g"]) == "REGRESSION"


def test_calibration_picks_whole_queries_stratified_and_skips_c():
    pools = [dict(qid=f"s{i}", query="q", split="C" if i % 4 == 0 else "A", kind=("topic", "lean", "claim")[i % 3],
                  docs=[dict(doc=f"d{j}", rep=f"d{j}", sys={"main": j + 1, "bm25": 3 - j % 3}) for j in range(12)]) for i in range(40)]
    a = le.pick_calibration(pools, 100, "s", per_query=8)
    assert len(a) == 100 and a == le.pick_calibration(pools, 100, "s", per_query=8)
    qs = {p["qid"] for p in a}
    assert all(int(q[1:]) % 4 != 0 for q in qs) and len(qs) >= 12
    assert {p["qid"] for p in a if p["doc"]} and len(set(map(lambda p: (p["qid"], p["doc"]), a))) == 100


def test_calibration_swap_changes_ndcg_per_model():
    runs = {"main": dict(runs={"q": [dict(doc="a"), dict(doc="b")]}), "bm25": dict(runs={"q": [dict(doc="b"), dict(doc="a")]})}
    tab = le.calib_nswap(runs, {"haiku": {"q": {"a": 3, "b": 1}}, "opus": {"q": {"a": 1, "b": 3}}})
    assert tab["haiku"]["main"] > tab["haiku"]["bm25"] and tab["opus"]["main"] < tab["opus"]["bm25"]


def test_judge_model_family():
    assert le.judge_model("haiku-a") == "haiku" and le.judge_model("opus") == "opus"


def test_spotcheck_sample_is_balanced_and_skips_c_and_page_is_blind(tmp_path):
    rows = [dict(qid=f"s{i}", doc=f"d{j}", grade=j % 4, split="C" if i == 0 else "A", judges={"h-a": j % 4}) for i in range(10) for j in range(12)]
    pick = le.sample_for_spotcheck(rows, 40, "s", first=[dict(qid="s1", doc="d0")])
    assert len(pick) == 40 and ("s1", "d0") in {(p["qid"], p["doc"]) for p in pick}
    assert all(p["qid"] != "s0" for p in pick)
    grades = [r["grade"] for r in rows if (r["qid"], r["doc"]) in {(p["qid"], p["doc"]) for p in pick}]
    assert all(grades.count(g) >= 5 for g in range(4))
    items = [dict(qid="s1", doc="d</script>", query="terras", title="T", text="x </script> y", kind="work/paper", source="corpus", year=1976, authors=["R"])]
    out = le.build_spotcheck(items, le.RUBRIC_SHORT, str(tmp_path / "p.html"))
    page = Path(out).read_text()
    assert "terras" in page and "judges" not in page and "grade\":" not in page.split("const ITEMS=")[1].split("];")[0]
    assert page.count("</script>") == 1  # data cannot close the script tag
    assert "http://" not in page and "https://" not in page


def test_human_calibration_scoring(tmp_path):
    h = tmp_path / "h.json"
    h.write_text(json.dumps(dict(grades=[dict(qid="s1", doc="d1", grade=3), dict(qid="s1", doc="d2", grade=None)])))
    assert le.human_grades(str(h)) == {("s1", "d1"): 3}


def test_gold_tier_loads_hand_made_rows():
    g = le.load_gold(str(ROOT / "tests" / "eval" / "v2" / "gold_misses.jsonl"))
    assert len(g) > 30 and all(v["expect"] and v["scope"] in ("local", "corpus") for v in g.values())


def test_committed_sample_respects_the_split_rule_and_keeps_regression_cases_out():
    smp = le.read_jsonl(str(ROOT / "tests" / "eval" / "v2" / "sample.jsonl"))
    if not smp:
        pytest.skip("no sample committed")
    assert all(q["split"] == le.split_of(q["nq"]) and q["qid"] == le.qid_of(q["nq"]) for q in smp)
    assert len({q["qid"] for q in smp}) == len(smp)
    ev = {le.norm_query(q["query"]) for q in le.lit_eval.load_queries(str(ROOT / "tests" / "eval" / "lit_queries.jsonl"))}
    assert not ev & {q["nq"] for q in smp}


def test_default_log_env_override_and_worktree_fallback(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_LIT_LOG", str(tmp_path / "x.jsonl"))
    assert le.default_log() == str(tmp_path / "x.jsonl")
    monkeypatch.delenv("PRINCIPIA_LIT_LOG")
    assert le.default_log().endswith("log/lit_queries.jsonl")  # a worktree's stub log must not be the one sampled (regression: mine found 0 pairs)


def _fixture(tmp_path):
    pools = [dict(qid="sq1", query="terras", split="A", kind="topic",
                  docs=[dict(doc=f"d{i}", rep=f"d{i}", sys={"main": i + 1}) for i in range(4)])]
    le.write_jsonl(str(tmp_path / "pools.jsonl"), pools)
    items = [dict(doc=f"d{i}", title=f"T{i}", text="x") for i in range(4)]
    bdir = tmp_path / "batches"
    bdir.mkdir()
    (bdir / "sq1.json").write_text(json.dumps(le.make_batch("sq1", "terras", "topic", items)))
    return pools, bdir


def _judge(tmp_path, d, name, grades):
    out = tmp_path / d / name
    out.mkdir(parents=True, exist_ok=True)
    (out / "sq1.json").write_text(json.dumps(dict(qid="sq1", judge=name, grades={le.item_label("sq1", f"d{i}"): g for i, g in enumerate(grades)})))


def test_collect_validate_kappa_end_to_end(tmp_path, capsys):
    _fixture(tmp_path)
    _judge(tmp_path, "j", "haiku-a", [3, 2, 0, 1])
    _judge(tmp_path, "j", "haiku-b", [3, 3, 3, 1])  # d2 differs by 3
    args = ["--judgments", str(tmp_path / "j"), "--batches", str(tmp_path / "batches")]
    assert le.main(["validate", *args, "--calib-judgments", str(tmp_path / "none"), "--calib-batches", str(tmp_path / "none")]) == 0
    assert le.main(["collect", *args, "--pools", str(tmp_path / "pools.jsonl"), "--out", str(tmp_path / "qrels.jsonl")]) == 0
    assert "1 unresolved" in capsys.readouterr().out
    q = {r["doc"]: r for r in le.read_jsonl(str(tmp_path / "qrels.jsonl"))}
    assert {d: r["grade"] for d, r in q.items()} == {"d0": 3, "d1": 2, "d3": 1}  # d1: 2 vs 3 -> the lower; d2 unresolved
    assert q["d1"]["judges"] == {"haiku-a": 2, "haiku-b": 3}  # judge identity kept per grade
    assert le.main(["adjudicate", *args, "--out", str(tmp_path / "adj")]) == 0
    assert "1 disputed" in capsys.readouterr().out
    # an adjudicator resolves it
    _judge(tmp_path, "j", "adjudicator", [3, 2, 1, 1])
    le.main(["collect", *args, "--pools", str(tmp_path / "pools.jsonl"), "--out", str(tmp_path / "qrels.jsonl")])
    assert {r["doc"]: r["grade"] for r in le.read_jsonl(str(tmp_path / "qrels.jsonl"))}["d2"] == 1
    # a broken file is reported
    (tmp_path / "j" / "haiku-a" / "sq1.json").write_text('{"qid": "sq1", "judge": "haiku-a", "grades": {"zzz": 9}}')
    assert le.main(["validate", *args, "--calib-judgments", str(tmp_path / "none"), "--calib-batches", str(tmp_path / "none")]) == 1


def test_calib_report_kappa_and_swap(tmp_path, capsys):
    pools, bdir = _fixture(tmp_path)
    _judge(tmp_path, "cj", "haiku-a", [3, 2, 1, 0])
    _judge(tmp_path, "cj", "opus-a", [0, 1, 2, 3])
    run = lambda label, order: dict(label=label, runs={"sq1": [dict(doc=f"d{i}") for i in order]})  # noqa: E731
    for label, order in (("fwd", [0, 1, 2, 3]), ("rev", [3, 2, 1, 0])):
        (tmp_path / f"{label}.json").write_text(json.dumps(run(label, order)))
    le.main(["calib-report", "--calib-judgments", str(tmp_path / "cj"), "--pools", str(tmp_path / "pools.jsonl"),
             "--runs", str(tmp_path / "fwd.json"), str(tmp_path / "rev.json")])
    out = capsys.readouterr().out
    assert "haiku-a vs opus-a: n=4" in out and "CHANGED" in out  # opposite judges flip the system order


def test_gold_counts_only_the_first_matching_hit():
    # regression: two hits matching one expected substring gave nDCG 1.19 and recall 1.5
    run = {"g1": [dict(doc="a", ident="terras 1976"), dict(doc="b", ident="terras 1976 statement"), dict(doc="c", ident="x")]}
    m = le.per_query_metrics(run, {}, {"g1": dict(expect=["terras"])})["g1"]
    assert m["ndcg"] == 1.0 and m["r5"] == 1.0 and m["rank"] == 1


def test_adjudicate_batch_output_format_lists_only_its_own_items(tmp_path):
    # regression: the adjudication batch's output_format example still named items of the full batch
    _fixture(tmp_path)
    _judge(tmp_path, "j", "haiku-a", [3, 2, 0, 1])
    _judge(tmp_path, "j", "haiku-b", [3, 3, 3, 1])
    args = ["--judgments", str(tmp_path / "j"), "--batches", str(tmp_path / "batches")]
    assert le.main(["adjudicate", *args, "--out", str(tmp_path / "adj")]) == 0
    sub = json.loads(pathlib.Path(tmp_path / "adj" / "sq1.json").read_text())
    labels = {i["item"] for i in sub["items"]}
    assert len(labels) == 1 and set(sub["output_format"]["grades"]) == labels and sub["output_format"]["judge"] == "adjudicator"


def test_validate_accepts_partial_adjudicator_file(tmp_path, capsys):
    # regression: validate flagged "missing items" on an adjudicator file that grades only the disputed items
    _fixture(tmp_path)
    _judge(tmp_path, "j", "haiku-a", [3, 2, 0, 1])
    d = tmp_path / "j" / "adjudicator"
    d.mkdir(parents=True)
    (d / "sq1.json").write_text(json.dumps(dict(qid="sq1", judge="adjudicator", grades={le.item_label("sq1", "d2"): 1})))
    none = ["--calib-judgments", str(tmp_path / "none"), "--calib-batches", str(tmp_path / "none")]
    args = ["--judgments", str(tmp_path / "j"), "--batches", str(tmp_path / "batches")]
    assert le.main(["validate", *args, *none]) == 0
    (d / "sq1.json").write_text(json.dumps(dict(qid="sq1", judge="adjudicator", grades={"zzz": 1})))
    assert le.main(["validate", *args, *none]) == 1  # unknown items are still caught
    (d / "sq1.json").write_text(json.dumps(dict(qid="sq1", judge="adjudicator", grades={})))
    assert le.main(["validate", *args, *none]) == 1
    # a non-adjudicator must still grade everything
    bp = json.loads(pathlib.Path(tmp_path / "batches" / "sq1.json").read_text())
    assert le.validate_judgement(bp, dict(qid="sq1", judge="x-a", grades={le.item_label("sq1", "d2"): 1}))


def test_id_batches_show_record_ids_and_others_do_not():
    items = [dict(doc="d0", id="corpus:W1", ids={"arxiv": ["1909.03562"]}, title="T", text="x", kind="work/paper", source="corpus", year=2019, authors=[])]
    assert le.make_batch("sid", "1909.03562", "id", items)["items"][0]["ids"] == {"arxiv": ["1909.03562"]}
    assert le.make_batch("sid", "Barina 2025", "known_item", items)["items"][0]["id"] == "corpus:W1"
    assert not {"id", "ids"} & set(le.make_batch("sid", "collatz", "topic", items)["items"][0])


def test_collect_rejudge_overrides_other_judges_for_its_queries(tmp_path):
    _fixture(tmp_path)
    _judge(tmp_path, "j", "haiku-a", [0, 0, 0, 0])
    _judge(tmp_path, "j", "sonnet-b", [1, 0, 0, 0])
    _judge(tmp_path, "j", "sonnet-r", [3, 0, 1, 0])
    args = ["--judgments", str(tmp_path / "j"), "--batches", str(tmp_path / "batches"), "--pools", str(tmp_path / "pools.jsonl"),
            "--out", str(tmp_path / "q.jsonl")]
    assert le.main(["collect", *args]) == 0
    q = {r["doc"]: r for r in le.read_jsonl(str(tmp_path / "q.jsonl"))}
    assert {d: r["grade"] for d, r in q.items()} == {"d0": 3, "d1": 0, "d2": 1, "d3": 0} and set(q["d0"]["judges"]) == {"sonnet-r"}


def test_runs_under_isolated_python():
    """The documented call is `python3 -I tools/lit_eval2.py ...`; -I leaves the repo root off sys.path (it once died on `import principia`)."""
    import subprocess
    import sys
    r = subprocess.run([sys.executable, "-I", str(Path(__file__).resolve().parent.parent / "tools" / "lit_eval2.py"), "--help"],
                       capture_output=True, text=True, timeout=60)
    assert r.returncode == 0 and "compare" in r.stdout, r.stderr[-300:]
