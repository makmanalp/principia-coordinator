import json  # noqa: F401
import os
import time

import pytest

from principia import finish, jobs, paths


@pytest.fixture(autouse=True)
def jobdir(tmp_path, monkeypatch):
    monkeypatch.setattr(paths, "LOG", tmp_path / "log")
    yield
    for rec in jobs.records():  # safety net: only our own recorded test jobs
        if jobs.is_live(rec):
            jobs.stop(rec, grace=1)


def _reap():
    try:
        while True:
            if os.waitpid(-1, os.WNOHANG) == (0, 0):
                break
    except ChildProcessError:
        pass


def test_run_list_stop(capsys):
    rec = jobs.run("a", ["sleep", "30"], owner="W1")
    assert jobs.is_live(rec) and rec["pgid"] == rec["pid"]
    jobs.cmd_list(None, False)
    out = capsys.readouterr().out
    assert "a  owner=W1  running" in out
    with pytest.raises(SystemExit):
        jobs.run("a", ["sleep", "30"])
    ok, msg = jobs.stop(rec, grace=3)
    assert ok and "stopped" in msg
    _reap()
    assert not jobs.is_live(rec)
    jobs.cmd_list(None, False)
    assert "no jobs" in capsys.readouterr().out
    jobs.cmd_list(None, True)
    assert "exited" in capsys.readouterr().out


def test_log_and_tail(capsys):
    jobs.run("p", ["python3", "-c", "print('hello'); print('last line')"])
    assert _wait_exit("p") is not None
    _reap()
    assert jobs.main(["tail", "p", "-n", "1"]) == 0
    assert capsys.readouterr().out.strip() == "last line"


def test_sigkill_after_grace():
    rec = jobs.run("stub", ["python3", "-c", "import signal,time;signal.signal(signal.SIGTERM,signal.SIG_IGN);"
                                             "print('armed',flush=True);time.sleep(30)"])
    _wait_log("stub", "armed")  # SIGTERM is ignored from here on
    ok, msg = jobs.stop(rec, grace=0.5)
    assert ok and "SIGKILL" in msg
    _reap()


def test_start_time_mismatch_refused():
    rec = jobs.run("b", ["sleep", "30"])
    fake = dict(rec, start="Mon Jan  1 00:00:00 2001")
    ok, msg = jobs.stop(fake, grace=1)
    assert not ok and "start time" in msg
    assert jobs.is_live(rec)  # untouched


def test_dead_pid_refused():
    rec = jobs.run("c", ["true"])
    assert _wait_exit("c") is not None
    _reap()
    ok, msg = jobs.stop(rec)
    assert not ok and "not alive" in msg
    assert jobs.main(["stop", "nosuch"]) == 1


def test_stop_owner():
    a = jobs.run("o1", ["sleep", "30"], owner="X")
    b = jobs.run("o2", ["sleep", "30"], owner="X")
    c = jobs.run("o3", ["sleep", "30"], owner="Y")
    msgs = jobs.stop_owner("X", grace=3)
    assert len(msgs) == 2
    _reap()
    assert not jobs.is_live(a) and not jobs.is_live(b) and jobs.is_live(c)


def test_finish_stops_owner_jobs(monkeypatch, capsys):
    rec = jobs.run("f1", ["sleep", "30"], owner="Sorbet99")
    monkeypatch.setattr(finish, "find_agent", lambda w: None)
    monkeypatch.setattr(finish, "git", lambda *a: type("R", (), {"returncode": 0, "stderr": ""})())
    monkeypatch.setattr(finish, "REPO", paths.LOG.parent)
    (paths.LOG).mkdir(exist_ok=True)
    monkeypatch.setattr("principia.begin.pop_class", lambda w: None)
    finish.main(["Sorbet99", "thinking", "none", "done", "x"])
    out = capsys.readouterr().out
    assert "jobs: f1: " in out
    _reap()
    assert not jobs.is_live(rec)


def test_gc(capsys):
    jobs.run("old", ["true"])
    jobs.run("new", ["true"])
    assert _wait_exit("old") is not None and _wait_exit("new") is not None
    _reap()
    p = paths.LOG / "jobs" / "old.json"
    t = time.time() - 8 * 86400
    os.utime(p, (t, t))
    jobs.cmd_gc()
    assert not p.exists() and not (paths.LOG / "jobs" / "old.log").exists()
    assert (paths.LOG / "jobs" / "new.json").exists()


def _wait_log(name, marker, secs=25):
    """Poll a job's log until it holds `marker` (the job says when it is ready)."""
    log = paths.LOG / "jobs" / f"{name}.log"
    for _ in range(secs * 20):
        if log.exists() and marker in log.read_text():
            return
        time.sleep(0.05)
    raise AssertionError(f"{name}: no {marker!r} in its log after {secs} s")


def _wait_exit(name, secs=25):
    for _ in range(secs * 5):
        if jobs.exit_status(name) is not None:
            return jobs.exit_status(name)
        time.sleep(0.2)
    return None


def test_mem_cap_kills_and_says_why(capsys):
    from principia import guard
    # The hog keeps writing its pages: under memory pressure macOS compresses idle ones, the RSS the wrapper polls drops
    # under the cap, and a sleeping hog then exits 0. Under load the 2 s poll and the start-up are slow: long deadlines.
    code = ("import time\nx = bytearray(600 << 20)\nend = time.time() + 150\nwhile time.time() < end:\n"
            "    x[::16384] = bytes(len(range(0, len(x), 16384)))\n    time.sleep(0.1)\n")
    jobs.run("hog", ["python3", "-c", code], mem_gb=0.3)
    st = _wait_exit("hog", secs=120)
    _reap()
    assert st not in (None, 0)
    jobs.main(["tail", "hog", "-n", "3"])
    assert "JOB MEMORY CAP" in capsys.readouterr().out
    assert guard.cap_kind() in ("AS", None)


def test_mem_cap_zero_means_no_cap():
    jobs.run("ok", ["python3", "-c", "x = bytearray(50 << 20)"], mem_gb=0)
    assert _wait_exit("ok") == 0
    _reap()
