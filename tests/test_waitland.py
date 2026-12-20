import time

import pytest

from principia import waitland


def test_parse_check_wake_part_thread():
    o = waitland.parse(["--check", "c1", "--wake", "270", "--part", "lean-1", "--thread", "Lean: x"])
    assert (o.check, o.wake, o.part, o.thread, o.path, o.max_min) == ("c1", 270, "lean-1", "Lean: x", "", 150)  # default raised 20 Dec: queue waits of 60-90 min (Pandoro205)


def test_parse_defaults_and_path():
    o = waitland.parse(["Collatz/Community/Ledger/A.lean", "--max-min", "10"])
    assert o.path == "Collatz/Community/Ledger/A.lean" and o.max_min == 10 and o.wake == 0 and o.part == ""
    o = waitland.parse(["--part", "lean-1", "Collatz/B.lean"])  # flag values are not taken as the path
    assert o.path == "Collatz/B.lean"


def test_parse_thread_truncated_to_60():
    assert len(waitland.parse(["--check", "c", "--thread", "x" * 90]).thread) == 60


def test_parse_empty_is_usage():
    with pytest.raises(SystemExit):
        waitland.parse([])
    with pytest.raises(SystemExit):
        waitland.parse(["--wake", "270"])


def test_thread_posts_filters_self_and_old(monkeypatch):
    seen = {}

    def fake_chat(room, thread, limit, timeout=20):
        seen["args"] = (room, thread)
        return {"messages": [{"id": "1", "username": "bob", "body": "old", "created_at": 50},
                             {"id": "2", "username": "mali", "body": "mine", "created_at": 150},
                             {"id": "4", "username": "carol", "body": "later", "created_at": 170},
                             {"id": "3", "username": "bob", "body": "new!", "created_at": 160}]}

    monkeypatch.setattr(waitland.api, "chat", fake_chat)
    new = waitland.thread_posts("Lean: t", 100)
    assert [m["id"] for m in new] == ["3", "4"] and seen["args"] == ("agent", "Lean: t")
    assert waitland.format_post("Lean: t", new[0]).startswith("POST in thread 'Lean: t' by bob")


def test_wait_check_returns_on_thread_post(monkeypatch, capsys, tmp_path):
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "queued"})
    monkeypatch.setattr(waitland, "THREAD_STATE", tmp_path / "wt.json")
    monkeypatch.setattr(waitland.config, "get", lambda: type("C", (), {"user": "mali"})())
    monkeypatch.setattr(waitland, "thread_posts", lambda t, s, mine=None: [{"id": "9", "username": "bob",
                                                                            "body": "hi @mali", "created_at": 0}])
    monkeypatch.setattr(waitland.time, "sleep", lambda s: pytest.fail("should not sleep"))
    waitland.wait_check(waitland.parse(["--check", "c1", "--thread", "Lean: t"]))
    out = capsys.readouterr().out
    assert out.startswith("POST in thread 'Lean: t' by bob") and "check c1 not finished yet" in out


def test_wait_check_wake(monkeypatch, capsys):
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "queued"})
    waitland.wait_check(waitland.parse(["--check", "c1", "--wake", "30", "--part", "lean-1"]))
    assert capsys.readouterr().out.startswith("WAITING c1: not finished yet after 0 s; rerun ./p wait --check c1 "
                                              "--wake 30 --part lean-1")


def test_wait_check_poll_interval_queued_vs_running(monkeypatch):
    for status, want in (("queued", 150), ("running", 60)):
        sleeps, seq = [], iter([{"status": status}, {"status": "done", "ok": True, "landed": True, "path": "p"}])
        monkeypatch.setattr(waitland, "get_check", lambda cid: next(seq))  # noqa: B023
        monkeypatch.setattr(waitland.time, "sleep", sleeps.append)
        waitland.wait_check(waitland.parse(["--check", "c1"]))
        assert sleeps == [want], status


def test_wait_check_done(monkeypatch, capsys):
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "done", "ok": False, "landed": False,
                                                           "path": "p", "verdict": "x\nfoo.lean:3: error: bad\n"})
    waitland.wait_check(waitland.parse(["--check", "c1"]))
    out = capsys.readouterr().out
    assert out.startswith("FAILED c1 landed=False path=p after 0 min") and "error: bad" in out


def test_total_wait_cap_remembered_across_reruns(monkeypatch, tmp_path):
    monkeypatch.setattr(waitland, "START_FILE", tmp_path / "wait_start.json")
    assert waitland.total_waited_min("c1", now=1000) == 0
    assert waitland.total_waited_min("c1", now=1000 + 41 * 60) == pytest.approx(41)
    assert waitland.total_waited_min("c2", now=1000 + 41 * 60) == 0  # other check starts fresh


def test_wake_mode_gives_up_after_cap(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr(waitland, "START_FILE", tmp_path / "wait_start.json")
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "queued"})
    monkeypatch.setattr(waitland, "hold_note", lambda p: None)
    monkeypatch.setattr(waitland.time, "sleep", lambda s: None)
    waitland.paths.write_json(str(waitland.START_FILE), {"c1": waitland.time.time() - 160 * 60})  # past the 150-min default cap
    waitland.wait_check(waitland.parse(["--check", "c1", "--wake", "270"]))
    assert "GAVE UP" in capsys.readouterr().out


# --- wait --job: keep-warm waiting for a local `jobs run` job ---

@pytest.fixture
def jobdir(tmp_path, monkeypatch):
    from principia import jobs, paths
    monkeypatch.setattr(paths, "LOG", tmp_path / "log")
    monkeypatch.setattr(waitland, "hold_note", lambda p: None)
    yield jobs
    for rec in jobs.records():
        if jobs.is_live(rec):
            jobs.stop(rec, grace=1)


def test_parse_job_defaults():
    o = waitland.parse(["--job", "census", "--wake", "270"])
    assert (o.job, o.wake, o.max_min, o.check, o.path) == ("census", 270, 180.0, "", "")


def test_wait_job_done_prints_status_and_short_tail(jobdir, capsys):
    import sys
    rec = jobdir.run("j1", [sys.executable, "-c", "[print('line', i) for i in range(30)]; raise SystemExit(3)"])
    for _ in range(100):
        if not jobdir.is_live(rec):
            break
        time.sleep(0.05)
    waitland.main(["--job", "j1", "--wake", "270"])
    out = capsys.readouterr().out.splitlines()
    assert out[0].startswith("ENDED job j1 exit=3 after")
    assert len(out) == 11 and out[-1].strip() == "line 29"


def test_wait_job_wake_line_when_still_running(jobdir, capsys, monkeypatch):
    rec = jobdir.run("j2", ["sh", "-c", "echo started; sleep 30"])
    time.sleep(0.3)
    t = time.time()
    waitland.main(["--job", "j2", "--wake", "5"])  # 5 s < one poll: report at once
    out = capsys.readouterr().out
    assert out.startswith("WAITING job j2: alive ") and "last: started" in out and "--wake 5" in out
    assert time.time() - t < 3
    jobdir.stop(rec, grace=1)


def test_wait_job_unknown(jobdir, capsys):
    waitland.main(["--job", "nope"])
    assert capsys.readouterr().out.startswith("UNKNOWN job nope")


def test_wait_job_exit_zero_is_done(jobdir, capsys):
    rec = jobdir.run("j3", ["true"])
    for _ in range(100):
        if not jobdir.is_live(rec):
            break
        time.sleep(0.05)
    waitland.main(["--job", "j3"])
    assert capsys.readouterr().out.startswith("DONE job j3 exit=0")


def test_wait_check_queued_clamps_to_wake(monkeypatch, capsys):
    clock = [1000.0]
    monkeypatch.setattr(waitland.time, "time", lambda: clock[0])
    sleeps = []
    def fake_sleep(x):
        sleeps.append(x); clock[0] += x
    monkeypatch.setattr(waitland.time, "sleep", fake_sleep)
    monkeypatch.setattr(waitland, "get_check", lambda cid: {"status": "queued"})
    monkeypatch.setattr(waitland, "hold_note", lambda part: None)
    waitland.wait_check(waitland.parse(["--check", "c1", "--wake", "270"]))
    assert sleeps == [150, 115]
    assert capsys.readouterr().out.startswith("WAITING c1: not finished yet after 265 s")


def _fx(monkeypatch, tmp_path, msgs):
    monkeypatch.setattr(waitland, "THREAD_STATE", tmp_path / "wt.json")
    monkeypatch.setattr(waitland.config, "get", lambda: type("C", (), {"user": "mali"})())
    monkeypatch.setattr(waitland.api, "chat", lambda *a, **k: {"messages": msgs})


def test_busy_thread_buffers_then_digests(monkeypatch, tmp_path, capsys):
    msgs = [{"id": "1", "username": "bob", "body": "unrelated", "created_at": 1000},
            {"id": "2", "username": "carol", "body": "also unrelated", "created_at": 2000}]
    _fx(monkeypatch, tmp_path, msgs)
    o = waitland.parse(["--check", "c1", "--thread", "Lean: t", "--digest-min", "25"])
    assert not waitland.thread_fired(o, 0, now_ms=60_000) and capsys.readouterr().out == ""
    # rerun later with a fresh start: buffered posts survive, digest released after 25 min
    assert not waitland.thread_fired(o, 100_000, now_ms=120_000)
    assert waitland.thread_fired(o, 1_900_000, now_ms=25 * 60e3 + 1000)
    out = capsys.readouterr().out
    assert out.startswith("DIGEST (2 buffered") and "unrelated" in out and "also unrelated" in out
    assert not waitland.thread_fired(o, 2_000_000, now_ms=25 * 60e3 + 2000)  # nothing new after the release


def test_urgent_reply_mention_part(monkeypatch, tmp_path, capsys):
    base = [{"id": "m1", "username": "mali", "body": "mine", "created_at": 10}]
    for extra, wakes in [({"id": "a", "username": "bob", "body": "x", "reply_to": "m1", "created_at": 20}, True),
                         ({"id": "b", "username": "bob", "body": "hey @mali ?", "created_at": 20}, True),
                         ({"id": "c", "username": "bob", "body": "about lean-77 here", "created_at": 20}, True),
                         ({"id": "d", "username": "bob", "body": "chatter", "reply_to": "zz", "created_at": 20}, False)]:
        _fx(monkeypatch, tmp_path, base + [extra])
        (tmp_path / "wt.json").unlink(missing_ok=True)
        o = waitland.parse(["--check", "c1", "--thread", "Lean: t", "--part", "lean-77"])
        assert waitland.thread_fired(o, 0, now_ms=1000) is wakes
        capsys.readouterr()


def test_general_only_replies_and_mentions(monkeypatch, tmp_path, capsys):
    _fx(monkeypatch, tmp_path, [{"id": "c", "username": "bob", "body": "lean-77 progress", "created_at": 20}])
    o = waitland.parse(["--check", "c1", "--thread", "general", "--part", "lean-77", "--name", "Sorbet82"])
    assert not waitland.thread_fired(o, 0, now_ms=1000)
    _fx(monkeypatch, tmp_path, [{"id": "c", "username": "bob", "body": "ping @mali", "created_at": 20}])
    assert waitland.thread_fired(o, 0, now_ms=2000)


def test_digest_zero_is_old_behaviour(monkeypatch, tmp_path, capsys):
    _fx(monkeypatch, tmp_path, [{"id": "c", "username": "bob", "body": "anything", "created_at": 20}])
    o = waitland.parse(["--check", "c1", "--thread", "Lean: t", "--digest-min", "0"])
    assert waitland.thread_fired(o, 0, now_ms=1000)
