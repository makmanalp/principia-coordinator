"""principia cost: transcript lookup and spend arithmetic on a small synthetic transcript."""
import json
import pathlib

import pytest

from principia import cost

AID = "a1b2c3d4e5f60718"


def _msg(mid, req, model, inp, out, cr, cw, cw1h=0):
    return {"type": "assistant", "requestId": req, "message": {
        "id": mid, "role": "assistant", "model": model,
        "usage": {"input_tokens": inp, "output_tokens": out, "cache_read_input_tokens": cr,
                  "cache_creation_input_tokens": cw,
                  "cache_creation": {"ephemeral_1h_input_tokens": cw1h, "ephemeral_5m_input_tokens": cw - cw1h}}}}


@pytest.fixture
def sess(tmp_path):
    d = tmp_path / "proj" / "sess-1" / "subagents"
    d.mkdir(parents=True)
    rows = [
        {"type": "user", "message": {"role": "user", "content": "You are WORKER Pandoro82 (Opus 5.5), a tooling worker"}},
        _msg("m1", "r1", "claude-opus-5-5", 10, 1000, 0, 20000),
        _msg("m1", "r1", "claude-opus-5-5", 10, 1000, 0, 20000),  # streamed duplicate: counted once
        "not json",
        _msg("m2", "r2", "claude-opus-5-5", 2, 500, 20000, 5000, cw1h=1000),
    ]
    p = d / f"agent-{AID}.jsonl"
    p.write_text("".join((r if isinstance(r, str) else json.dumps(r)) + "\n" for r in rows))
    other = d / "agent-ffff0000ffff0000.jsonl"
    other.write_text(json.dumps({"type": "user", "message": {"role": "user", "content": "WORKER Pandoro820 go"}}) + "\n")
    return tmp_path / "proj"


def test_totals_dedupe_rates_and_context(sess):
    t = cost.usage_totals(sess / "sess-1" / "subagents" / f"agent-{AID}.jsonl")
    assert (t["input"], t["output"], t["cache_read"], t["cache_write"], t["turns"]) == (12, 1500, 20000, 25000, 2)
    assert t["context"] == 2 + 20000 + 5000
    # opus: in 4, out 20, write 5 (1 h: 8), read 0.2 per M
    want = (12 * 4 + 1500 * 20 + 24000 * 5 + 1000 * 8 + 20000 * 0.2) / 1e6
    assert t["cost"] == pytest.approx(want)
    assert t["models"] == ["claude-opus-5-5"]


def test_family_fallback():
    assert cost.family("claude-fable-5-2") == "fable"
    assert cost.family("claude-sonnet-4-6") == "sonnet"
    assert cost.family(None) == cost.DEFAULT_FAMILY


def test_resolve_explicit_agent_and_id(sess):
    _, p = cost.resolve("me", agent=AID, env={}, cwd="/x", dirs=[sess])
    assert p.name == f"agent-{AID}.jsonl"
    _, p = cost.resolve(AID, env={}, cwd="/x", dirs=[sess])
    assert p.name == f"agent-{AID}.jsonl"


def test_resolve_me_from_worktree_cwd(sess):
    label, p = cost.resolve("me", env={}, cwd=f"/r/.claude/worktrees/agent-{AID}/sub", dirs=[sess])
    assert p.stem == f"agent-{AID}" and label == AID


def test_resolve_me_via_active_md(sess, tmp_path):
    act = tmp_path / "active.md"
    act.write_text(f"| name | model | agent id | part |\n|---|---|---|---|\n| Pandoro82 | Opus | {AID} | x |\n"
                   "| Sorbet1 | Sonnet | ? | y |\n")
    label, p = cost.resolve("me", env={"PRINCIPIA_WORKER": "Pandoro82"}, cwd="/x", dirs=[sess], active=act)
    assert label == "Pandoro82" and p.stem == f"agent-{AID}"
    assert cost.agent_from_active("Sorbet1", act) is None


def test_resolve_by_name_does_not_match_prefix(sess, tmp_path):
    label, p = cost.resolve("Pandoro82", env={}, cwd="/x", dirs=[sess], active=tmp_path / "none.md")
    assert p.stem == f"agent-{AID}"
    with pytest.raises(SystemExit):
        cost.resolve("Pandoro8", env={}, cwd="/x", dirs=[sess], active=tmp_path / "none.md")


def test_resolve_me_without_hints_says_how(sess):
    with pytest.raises(SystemExit, match="PRINCIPIA_WORKER"):
        cost.resolve("me", env={}, cwd="/x", dirs=[sess])


def test_line_format():
    t = dict(cost=3.414, input=120, output=18000, cache_read=2_100_000, cache_write=140_000, context=85_000, turns=9)
    assert cost.line("Pandoro82", t) == ("Pandoro82: $3.41 so far (in 120 / out 18k / cache r 2.1M w 140k), "
                                         "context ~85k, 9 turns")


def test_budget_nudge_soft():
    assert cost.nudge(2.0, 6) == "" and cost.nudge(1.0, None) == ""
    assert cost.nudge(3.6, 6) == "NUDGE: 60% of $6 budget used; is there a computation you can run now?"
    assert "100% of $6" in cost.nudge(6.0, 6) and "not a stop" in cost.nudge(9.0, 6)


def test_budget_flag_never_blocks(sess, monkeypatch, capsys):
    monkeypatch.setattr(cost, "resolve", lambda t, agent=None: ("W", pathlib.Path("agent-x.jsonl")))
    monkeypatch.setattr(cost, "usage_totals", lambda p: dict(cost=5.0, input=1, output=1, cache_read=1, cache_write=1,
                                                             context=1, turns=1, models=[]))
    assert cost.main(["me", "--budget", "6"]) == 0
    assert "NUDGE: 83% of $6" in capsys.readouterr().out
    assert cost.main(["me", "--budget", "x"]) == 2


def test_resolve_me_never_guesses_newest_active(sess, tmp_path):
    """Regression (#307): with no env/cwd hint, another worker's latest ./p begin record must not be used."""
    act = tmp_path / "active.md"
    act.write_text(f"| name | model | agent id | part |\n|---|---|---|---|\n| Pandoro82 | Opus | {AID} | x |\n")
    act.write_text(act.read_text().replace(AID, "00000000aaaaaaaa"))  # no live transcript: nothing to go on
    with pytest.raises(SystemExit, match="run ./p begin first or set PRINCIPIA_WORKER"):
        cost.resolve("me", env={}, cwd="/x", dirs=[sess], active=act)


def test_resolve_me_after_begin_without_env(sess, tmp_path):
    """#451: after ./p begin, with no env var and cwd outside a worktree, the one recently active worker is found."""
    act = tmp_path / "active.md"
    act.write_text(f"| name | model | agent id | part |\n|---|---|---|---|\n| Pandoro82 | Opus | {AID} | x |\n| Old | Opus | 00000000aaaaaaaa | y |\n")
    label, p = cost.resolve("me", env={}, cwd="/x", dirs=[sess], active=act)
    assert label == "Pandoro82" and p.name == f"agent-{AID}.jsonl"


def test_resolve_me_ambiguous_says_how_to_set_env(sess, tmp_path):
    act = tmp_path / "active.md"
    act.write_text(f"| name | model | agent id | part |\n|---|---|---|---|\n| A1 | Opus | {AID} | x |\n| B2 | Opus | ffff0000ffff0000 | y |\n")
    with pytest.raises(SystemExit, match="several workers are active.*PRINCIPIA_WORKER"):
        cost.resolve("me", env={}, cwd="/x", dirs=[sess], active=act)


def test_unpriced_model_is_not_logged_as_free(tmp_path, monkeypatch, capsys):
    """ccusage has no price for claude-sonnet-5-6 and says totalCost 0: six workers were logged at $0.00 (#475).
    The transcript lives in a project dir that principia.toml's sessions_dir does not name (a worktree run)."""
    from principia import cost, finish, logrun, paths

    d = tmp_path / ".claude" / "projects" / "-some-worktree" / "s1" / "subagents"
    d.mkdir(parents=True)
    f = d / "agent-abcdef0123456789.jsonl"
    f.write_text(
        json.dumps({"timestamp": "2026-12-22T00:00:00Z", "message": {"role": "user", "content": "You are WORKER Zed7."}})
        + "\n"
        + json.dumps({"timestamp": "2026-12-22T00:01:00Z", "requestId": "r1", "message": {
            "role": "assistant", "id": "m1", "model": "claude-sonnet-5-6",
            "usage": {"input_tokens": 1000, "output_tokens": 100_000}}})
        + "\n"
    )
    monkeypatch.setattr(pathlib.Path, "home", classmethod(lambda cls: tmp_path))
    monkeypatch.setattr(paths, "sessions", lambda: tmp_path / "nowhere")
    monkeypatch.setattr(logrun, "LOG", tmp_path / "workers.jsonl")
    monkeypatch.setattr(logrun, "ccusage", lambda p: (
        {"inputTokens": 1000, "outputTokens": 100_000, "cacheCreationTokens": 0, "cacheReadTokens": 0,
         "totalCost": 0, "unpricedModels": ["claude-sonnet-5-6"]}, ["claude-sonnet-5-6"]))
    assert finish.find_agent("Zed7") == "abcdef0123456789"
    assert finish.find_agent("Zed") is None
    logrun.add("abcdef0123456789", "Zed7", "tooling", "none", "done")
    row = json.loads((tmp_path / "workers.jsonl").read_text())
    assert (row["cost_usd"], row["cost_source"]) == (1.0, "list-rate")
    assert cost.ccusage_cost(f) == pytest.approx(1.002)
