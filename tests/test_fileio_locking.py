"""Shared state files survive concurrent writers (regression: parallel workers lost rows/ids, finish swept in staged files)."""
import json, multiprocessing as mp, os, subprocess, time  # noqa: F401

import pytest

from principia import begin, finish, fileio, logrun, backlog, lines  # noqa: F401

N_PROC, N_EACH = 8, 25


def _backlog_worker(js, md, k):
    backlog.JS, backlog.MD = js, md
    for i in range(N_EACH):
        backlog.main(["add", "lean", f"t{k}-{i}"])


def _logrun_worker(log, k):
    logrun.LOG = __import__("pathlib").Path(log)
    logrun.transcript = lambda a: None
    logrun.ccusage = lambda p: ({"inputTokens": 0, "outputTokens": 0, "cacheCreationTokens": 0,
                                 "cacheReadTokens": 0, "totalCost": 1.0}, [])
    logrun.scan = lambda p: ((None, None), 0, 0)
    for i in range(N_EACH):
        logrun.add(f"agent-{k}-{i}", f"W{k}", "lean", "p", "done")


def _claims_worker(path, k):
    begin.CLAIM_FILE = __import__("pathlib").Path(path)
    for i in range(N_EACH):
        begin.set_claim(f"w{k}-{i}", "c")


def _run(target, args_list):
    # not fork: under pytest-xdist the parent has threads (Python 3.12+ warns of a child deadlock)
    ctx = mp.get_context("forkserver" if "forkserver" in mp.get_all_start_methods() else "spawn")
    ps = [ctx.Process(target=target, args=a) for a in args_list]
    [p.start() for p in ps]
    [p.join(120) for p in ps]
    assert all(p.exitcode == 0 for p in ps)


def test_backlog_concurrent_add_no_lost_ids(tmp_path):
    js, md = str(tmp_path / "backlog.json"), str(tmp_path / "BACKLOG.md")
    _run(_backlog_worker, [(js, md, k) for k in range(N_PROC)])
    with open(js) as fh:
        d = json.load(fh)
    assert len(d["items"]) == N_PROC * N_EACH
    assert sorted(int(i) for i in d["items"]) == list(range(1, N_PROC * N_EACH + 1))


def test_logrun_concurrent_add_no_lost_rows(tmp_path):
    log = tmp_path / "workers.jsonl"
    _run(_logrun_worker, [(str(log), k) for k in range(N_PROC)])
    rows = [json.loads(l) for l in log.read_text().splitlines()]
    assert len({r["agent_id"] for r in rows}) == N_PROC * N_EACH == len(rows)


def test_claims_concurrent_set_no_lost_entries(tmp_path):
    p = tmp_path / "claims.json"
    _run(_claims_worker, [(str(p), k) for k in range(N_PROC)])
    assert len(json.loads(p.read_text())) == N_PROC * N_EACH


def test_lock_times_out_with_clear_message(tmp_path):
    p = tmp_path / "state.json"
    with fileio.locked(p):
        t0 = time.time()
        with pytest.raises(TimeoutError) as e:
            with fileio.locked(p, timeout=0.3):
                pass
    assert "could not lock" in str(e.value) and "state.json" in str(e.value)
    assert time.time() - t0 < 5
    with fileio.locked(p, timeout=0.3):  # free again after release
        pass


def test_atomic_write_uses_pid_tmp_and_leaves_no_tmp(tmp_path):
    p = tmp_path / "x.json"
    fileio.atomic_write(p, "hi")
    assert p.read_text() == "hi" and [f.name for f in tmp_path.iterdir()] == ["x.json"]


def test_finish_commits_only_its_own_paths(tmp_path, monkeypatch):
    def g(*a):
        return subprocess.run(["git", "-C", str(tmp_path), *a], capture_output=True, text=True, check=True).stdout
    g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
    (tmp_path / "log").mkdir(); (tmp_path / ".claims").mkdir()
    (tmp_path / "NOTES.md").write_text(""); (tmp_path / "log" / "digest.md").write_text("")
    (tmp_path / "log" / "active.md").write_text("| Worker | Model | Agent ID | Part |\n|---|---|---|---|\n| Me | Sonnet | a | p |\n")
    (tmp_path / "log" / "other.txt").write_text("a")
    g("add", "-A"); g("commit", "-qm", "init")
    (tmp_path / "log" / "other.txt").write_text("someone else's staged work")
    (tmp_path / "newfile.txt").write_text("n")
    g("add", "log/other.txt", "newfile.txt")
    for m in (begin, finish):
        monkeypatch.setattr(m, "REPO", tmp_path)
    monkeypatch.setattr(begin, "CLAIM_FILE", tmp_path / "log" / "claims.json")
    monkeypatch.setattr(begin, "CLASS_FILE", tmp_path / "log" / "classes.json")
    monkeypatch.setattr(finish, "find_agent", lambda w: None)
    monkeypatch.setattr("principia.jobs.stop_owner", lambda w: [])
    finish.main(["Me", "thinking", "p", "done", "r"])
    committed = g("show", "--name-only", "--format=", "HEAD").split()
    assert "NOTES.md" in committed and "log/other.txt" not in committed and "newfile.txt" not in committed
    assert set(g("diff", "--cached", "--name-only").split()) == {"log/other.txt", "newfile.txt"}
