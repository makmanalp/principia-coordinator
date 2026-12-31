"""Backlog #338: sweep precision rules (constants of <=4 digits, repeat cap with folding, pin/statement boosts) and tools/prior_eval.py."""
import collections
import importlib.util
import json
import pathlib

from principia import corpus, prior_sweep as ps


class R:
    def __init__(self, cite):
        self.cite = cite

    def get(self, k, d=None):
        return {"citation": self.cite}.get(k, d)


def _notes(n):
    return [{"id": f"n-{i:010d}", "author": "x", "title": "t", "created_at": 1_700_000_000_000 + i} for i in range(n)]


def _sweep(prior, body="plain note", n=8):
    return ps.sweep(since="2023-01-01T00:00:00Z", since_last=False, search=lambda *a, **k: {"notes": _notes(n)},
                    body_fn=lambda nid: body, prior_fn=prior, min_score=30, progress=0, wins_out=(w := collections.Counter())), w


# ---- rule 1: short constants are not evidence
def test_short_constants_do_not_count_in_the_sweep():
    t = "H = 0.0025 and 1.253 and 0.077 and 7.616 but also 0.46057 and 1.435618, 10000 and 200000"
    assert {"0.0025", "1.253", "0.077", "7.616"} <= set(corpus.constants_of(t))  # interactive prior unchanged
    kept = corpus.constants_of(t, ps.MIN_SIG)
    assert "0.46057" in kept and "1.435618" in kept
    assert not {"0.0025", "1.253", "0.077", "7.616"} & set(kept)
    assert "10000" not in kept and "200000" not in kept  # round integers still never count


def test_sweep_passes_min_sig(monkeypatch):
    seen = []
    monkeypatch.setattr(corpus, "prior", lambda t, n=8, min_sig=0: (seen.append(min_sig), ([], [], []))[1])
    from principia import unified
    monkeypatch.setattr(unified, "engine", lambda: "corpus")
    ps._rank_one({"id": "n-0000000000"}, lambda nid: "x", {}, None, False, False)
    assert seen == [ps.MIN_SIG]


# ---- rule 2: repeat cap, folded not dropped
def test_repeat_cap_folds_after_the_fifth_hit():
    pr = lambda text, n=8: ([(R("Hub (2026) H"), 100.0, ["claim ~ text: x"])], [], [])  # noqa: E731
    (rows, n, scores, new), wins = _sweep(pr)
    assert len(rows) == 8 and n == 8  # nothing dropped
    folded = [r for r in rows if "folded" in r["why"]]
    assert len(folded) == 3 and wins["Hub (2026) H"] == 8 and ps.REPEAT_K == 5
    assert sorted(r["score"] for r in rows)[-5:] == [100.0] * 5 and all(r["score"] < 100 for r in folded)
    assert ps.folded_lines(wins) == ["  Hub (2026) H: +3 more notes"]
    assert ps.folded_lines({"A": 5}) == []


def test_apply_repeat_pin_keeps_its_score():
    wins = collections.Counter({"P": 5})
    sc, why, folded = ps.apply_repeat(wins, "P", 80.0, "w", pin=True)
    assert sc == 80.0 and folded and "folded" in why
    sc2, _, f2 = ps.apply_repeat(wins, "P", 80.0, "w", pin=False)
    assert sc2 < 80.0 and f2


# ---- rule 3: boosts
def test_pin_and_statement_boosts():
    assert ps.is_pin("## [literature] Gu Table 4 pinned") and ps.is_pin("## [auditor] n-xyz recheck")
    assert ps.is_pin("## Validation of the 2-adic table") and not ps.is_pin("## [compute] cylinder slice 17")
    assert ps.boosts("## [compute] x", ["claim ~ text: abstract words"]) == (1.0, [])
    f, tags = ps.boosts("## [literature] x", ["claim ~ statement: Lemma 12"])
    assert tags == ["pin", "statement"] and abs(f - ps.PIN_BOOST * ps.STMT_BOOST) < 1e-9
    assert ps.boosts("## [compute] x", ["claim ~ statement: Lemma 12"])[1] == ["statement"]


def test_rank_note_boost_is_opt_in():
    pr = lambda t, n=8: ([(R("Gu (2026) G"), 30.0, ["claim ~ statement: Thm 1"])], [], [])  # noqa: E731
    plain = ps.rank_note("## [literature] Gu check\nbody", pr, jargon=False)
    boosted = ps.rank_note("## [literature] Gu check\nbody", pr, jargon=False, boost=True)
    assert plain[0] == 30.0 and boosted[0] > 30.0 * ps.PIN_BOOST and "[boost: pin+statement]" in boosted[3]
    assert ps.rank_note("## [compute] slice\nbody", pr, jargon=False, boost=True)[0] == 30.0 * ps.STMT_BOOST


def test_pin_hub_hits_are_folded_but_keep_their_score():
    pr = lambda text, n=8: ([(R("Gu (2026) G"), 60.0, ["claim ~ text: x"])], [], [])  # noqa: E731
    (rows, *_), wins = _sweep(pr, body="## [auditor] Gu recheck\nx")
    assert len(rows) == 8 and sum("folded" in r["why"] for r in rows) == 3
    assert all(r["score"] >= 60.0 * ps.PIN_BOOST - 0.1 for r in rows)  # a pin keeps its boosted score


# ---- tools/prior_eval.py
def _load_eval():
    spec = importlib.util.spec_from_file_location("prior_eval", pathlib.Path(ps.__file__).resolve().parents[1] / "tools" / "prior_eval.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def test_prior_eval_metrics_and_latest_verdict(tmp_path):
    pe = _load_eval()
    rows = [dict(note="n-1", link="L1", verdict="false", paper="P1", score=40), dict(note="n-1", link="L1", verdict="related", paper="P1", score=40),
            dict(note="n-2", link="L2", verdict="false", paper="P2", score=40), dict(note="n-3", link="L3", verdict="same", paper="P3", score=40),
            dict(note="n-4", link="L4", verdict="false", paper="P4", score=20)]
    p = tmp_path / "j.jsonl"
    p.write_text("\n".join(json.dumps(r) for r in rows) + "\n")
    j = pe.load_judged(str(p))
    assert len(j) == 4 and j[("n-1", "L1")]["verdict"] == "related"  # the later verdict wins
    scored = {"n-1": {"L1": (50.0, "w", False)}, "n-2": {"L2": (35.0, "w", True)},
              "n-3": {"L3": (10.0, "w", False)}, "n-4": {"other": (90.0, "w", False)}}
    m = pe.metrics(j, scored, 30.0)
    assert (m["surfaced"], m["surfaced_pos"], m["positives"]) == (2, 1, 2)
    assert m["precision"] == 0.5 and m["recall"] == 0.5 and m["headline"] == 1
    assert [x[0] for x in m["lost"]] == [("n-3", "L3")]  # the lost positive is listed
    assert pe.recorded(j, 30.0) == (3, 2)


# ---- tools/prior_eval.py: progress, resume, shards (backlog #365)
class _FakeCorpus:
    def __init__(self):
        self.calls = []

    def unified_prior(self, text, n=8, lit_only=False, min_sig=0, drop_numwords=False):
        self.calls.append((text, min_sig))
        return [({"citation": f"Gu (2026) {len(text) % 3}"}, 60.0 + len(text) % 7, ["claim ~ text: x"])], [], []


_TEXTS = {f"n-{i}": f"claim number {i % 3} about collatz stopping times" for i in range(6)}  # 3 distinct texts, each twice


def _scores(pe, cache):
    cfgs = [dict(c, min_score=30.0, min_sig=0 if c["min_sig"] is None else c["min_sig"], k=4 if c["k"] is None else c["k"])
            for c in pe.CONFIGS.values()]
    return [{n: v for n, v in pe.score_notes(_TEXTS, ps, _FakeCorpus(), c, cache).items()} for c in cfgs], cfgs


def test_prior_eval_dedup_progress_and_resume(tmp_path):
    pe = _load_eval()
    _, cfgs = _scores(pe, {})
    found = pe.discover(_TEXTS, ps, cfgs)
    assert len(found) == 3 * len({(c["min_sig"], bool(c.get("once"))) for c in cfgs})  # exact duplicates are one query
    out, fc, logs = tmp_path / "o.jsonl", _FakeCorpus(), []
    assert pe.fill_cache(found, {}, fc, str(out), progress=2, log=logs.append) == len(found)
    assert any("queries" in m and "ETA" in m for m in logs[1:])  # a progress line appears
    assert len(out.read_text().splitlines()) == len(found)
    with open(out, "a") as f:
        f.write('{"k": ["trunc')  # a killed run's half line
    cache = pe.load_rows([str(out)])
    fc2 = _FakeCorpus()
    assert pe.fill_cache(found, cache, fc2, str(out), log=logs.append) == 0 and not fc2.calls  # resume skips done rows


def test_prior_eval_sharded_matches_unsharded(tmp_path):
    pe = _load_eval()
    _, cfgs = _scores(pe, {})
    found = pe.discover(_TEXTS, ps, cfgs)
    outs = []
    for i in range(2):
        o = str(tmp_path / f"s{i}.jsonl")
        pe.fill_cache(found, {}, _FakeCorpus(), o, pe.parse_shard(f"{i}/2"), progress=0, log=lambda m: None)
        outs.append(o)
    merged = pe.load_rows(outs)
    assert set(merged) == set(found)
    whole = {}
    pe.fill_cache(found, whole, _FakeCorpus(), None, None, progress=0, log=lambda m: None)
    a, _ = _scores(pe, merged)
    b, _ = _scores(pe, whole)
    assert a == b
