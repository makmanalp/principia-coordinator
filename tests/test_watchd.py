"""watchd event writing + inbox cursor/wait (no network, no daemon)."""
import json
import os
import time
from collections.abc import Callable
from typing import Any

import pytest

from principia import inbox, paths, watch, watchd  # noqa: F401


@pytest.fixture
def box(monkeypatch, tmp_path):
    monkeypatch.setattr(watchd, "INBOX", tmp_path / "inbox.jsonl")
    monkeypatch.setattr(watchd, "MODE_FILE", tmp_path / "mode")
    monkeypatch.setattr(watchd, "WANT_PARTS", tmp_path / "want-parts")
    monkeypatch.setattr(watchd, "PIDFILE", tmp_path / "watchd.pid")
    monkeypatch.setattr(watchd, "HEALTH", tmp_path / "health.json")
    watchd._errs.clear()
    # the topics index is module state another test in the same process may have filled: with a topic present,
    # poll_chat -> check_duet reads that thread for real and the event count changes (flaky under -n, #600)
    monkeypatch.setattr(watch, "TOPICS", {})
    monkeypatch.setattr(inbox, "CURSOR", tmp_path / "inbox.cursor")
    return tmp_path


class FakeClock:
    """Stands in for inbox's `time` module: sleep() only advances the clock, so waits never depend on CPU load.
    `on_sleep` (run once, at the first sleep) is what happens while the waiter is asleep."""

    def __init__(self) -> None:
        self.now = time.time()
        self.slept = 0.0
        self.on_sleep: Callable[[], object] | None = None

    def time(self) -> float:
        return self.now

    def sleep(self, seconds: float) -> None:
        self.now += seconds
        self.slept += seconds
        assert self.slept < 3600, "the waiter never returned"
        hook, self.on_sleep = self.on_sleep, None
        if hook:
            hook()

    def __getattr__(self, name: str) -> Any:
        return getattr(time, name)


@pytest.fixture
def clock(monkeypatch):
    fake = FakeClock()
    monkeypatch.setattr(inbox, "time", fake)
    return fake


def events(box):
    return [json.loads(l) for l in (box / "inbox.jsonl").read_text().splitlines()]


def test_mode_default_and_policy(box):
    assert watchd.read_mode() == "day"
    (box / "mode").write_text("night\n")
    assert watchd.read_mode() == "night"
    (box / "mode").write_text("bogus")
    assert watchd.read_mode() == "day"
    human = "--- [human chat: erin · 12:00 UTC · m1]\nhi"
    maint = "--- [maintainer post by anton · 12:00 UTC · m2]\nx"
    mention = "--- [@mali mention by bob · 12:00 UTC · m3]\nx"
    hold = "--- [HOLD EXPIRING: lean-1 lapses in 5 min] t"
    part = "NEW    lean-9 [open] some part"
    act = "PARTWATCH 12:00 UTC: actionable open part(s): lean-9\nNEW lean-9"
    assert [watchd.is_urgent(t, "day") for t in (human, maint, mention, hold, part, act)] == [True] * 4 + [False, False]
    (box / "want-parts").touch()
    assert watchd.is_urgent(act, "day") and not watchd.is_urgent(part, "day")
    assert not watchd.is_urgent(act, "night") and not watchd.is_urgent(act, "sleep")
    (box / "want-parts").unlink()
    assert not watchd.is_urgent(act, "day")
    # always urgent, flag or not
    for t in ("PICKUP lean-2 by bob", "x cites our n-1", "OUR part lean-3 changed", "QUEUE STUCK 70 min", "STEER CHANGED"):
        assert watchd.is_urgent(t, "day")
    assert [watchd.is_urgent(t, "night") for t in (human, maint, mention, hold, part, act)] == [False, False, True, True, False, False]
    assert [watchd.is_urgent(t, "sleep") for t in (human, maint, mention, hold, part, act)] == [False, False, True, True, False, False]


def test_night_drops_maintainer_wakes(box):
    # #595, seen 30 Dec: agent-chat maintainer posts still woke the coordinator at night
    post = "--- [maintainer post by anton · 12:00 UTC · c0ca9e8a]\nsteer note"
    chat = "--- [human chat: anton · 12:00 UTC · 666f28a7]\nhello"
    for text in (post, chat):
        assert watchd.is_urgent(text, "day") and not watchd.is_urgent(text, "night")
    still = [
        "--- [@mali mention by anton · 12:00 UTC · m]\nx",
        "--- [HUMAN @mali (instruction, human chat) · 12:00 UTC · m]\nx",
        "--- [maintainer post by anton [cites our log: n-1] · 12:00 UTC · m]\nx",
        "12:00 UTC [OUR part thread: t] anton: reply",
        "PICKUP lean-2 by bob",
        "STEER CHANGED",
    ]
    assert all(watchd.is_urgent(t, "night") for t in still)


def test_emit_appends_json_lines(box):
    assert watchd.emit("chat", "--- [human chat: erin]\nhi") is True
    assert watchd.emit("digest", "bob: stuff", urgent=False) is False
    ev = events(box)
    assert [e["kind"] for e in ev] == ["chat", "digest"] and [e["urgent"] for e in ev] == [True, False]
    assert set(ev[0]) == {"ts", "kind", "urgent", "text"}


def test_poll_chat_routes_items_and_digest(box, monkeypatch):
    monkeypatch.setattr(watch, "check", lambda st: ["--- [HOLD EXPIRING: lean-1 lapses in 5 min] t",
                                                    "--- [human chat: erin · 1 · m]\nhi", "[fetch error agent: boom]"])
    monkeypatch.setattr(watch, "DIGEST", ["12:00 UTC bob: hello"])
    assert watchd.poll_chat({}) == 3
    kinds = [(e["kind"], e["urgent"]) for e in events(box)]
    assert kinds == [("hold", True), ("chat", True), ("error", False), ("digest", False)]


def test_parts_output(box):
    watchd.handle_parts_output("PARTWATCH 12:00: looked 5x at 80 parts (3 open); 0 change(s); nothing actionable")
    assert not (box / "inbox.jsonl").exists()
    watchd.handle_parts_output("PARTWATCH 12:00 UTC: actionable open part(s): lean-9\nNEW    lean-9 [open] t")
    watchd.handle_parts_output("TAKEN  lean-3 by bob: t\nPICKUP lean-4 cites our n-1: t")
    ev = events(box)
    assert len(ev) == 3 and not ev[0]["urgent"] and not ev[1]["urgent"] and ev[2]["urgent"]
    (box / "want-parts").touch()
    watchd.handle_parts_output("PARTWATCH 12:00 UTC: actionable open part(s): lean-9\nNEW    lean-9 [open] t")
    assert events(box)[-1]["urgent"]


def test_inbox_cursor_and_render(box, capsys):
    watchd.emit("parts", "TAKEN lean-3 by bob", urgent=False)
    watchd.emit("parts", "TAKEN lean-4 by bob", urgent=False)
    watchd.emit("chat", "--- [human chat: erin]\nhello", urgent=True)
    inbox.main([])
    out = capsys.readouterr().out
    assert "URGENT [chat" in out and "hello" in out and "routine: 2 unread (2 parts)" in out
    assert "TAKEN lean-3" not in out  # routine only as counts
    inbox.main([])
    assert "no unread events" in capsys.readouterr().out
    watchd.emit("chat", "--- [x]\nagain", urgent=True)
    inbox.main(["--peek"]); inbox.main([])
    assert capsys.readouterr().out.count("again") == 2  # peek did not advance


def test_inbox_partial_line_and_truncation(box):
    watchd.emit("chat", "a", urgent=True)
    with open(box / "inbox.jsonl", "a") as f:
        f.write('{"ts": 1, "kind": "chat", "urg')  # writer mid-line
    ev, pos = inbox.read_unread()
    assert len(ev) == 1
    inbox.set_cursor(10 ** 6)  # log was truncated/rotated
    assert len(inbox.read_unread()[0]) == 1


def test_wait_times_out_on_routine_only(box, clock, capsys):
    watchd.emit("parts", "TAKEN lean-3", urgent=False)
    t = clock.time()
    assert inbox.main(["--wait", "--timeout", "0.5"]) == 0
    assert 0.4 < clock.time() - t < 5
    assert "heartbeat" in capsys.readouterr().out


def test_wait_wakes_on_urgent(box, clock, capsys):
    clock.on_sleep = lambda: watchd.emit("chat", "--- [human chat: erin]\nwake up", urgent=True)
    t = clock.time()
    inbox.main(["--wait", "--timeout", "30"])
    assert clock.time() - t < 10 and "wake up" in capsys.readouterr().out


def test_daemon_alive(box):
    assert not watchd.daemon_alive()
    (box / "watchd.pid").write_text(str(os.getpid()))
    assert watchd.daemon_alive()


# ---- inbox --wait --rewake ----
import io


@pytest.fixture
def rw(box, monkeypatch):
    monkeypatch.setattr(inbox, "WAITER", box / "inbox.waiter")
    monkeypatch.setattr(inbox, "POLL", 0.02)
    (box / "watchd.pid").write_text(str(os.getpid()))
    return box


def run_rewake(args, capsys):
    code = inbox.rewake(args, stdin=io.StringIO("{}"))
    return code, capsys.readouterr().err


def test_rewake_watchd_down(rw, clock, capsys):
    (rw / "watchd.pid").unlink()
    code, err = run_rewake(["--timeout", "5"], capsys)
    assert code == 2 and "watchd is DOWN" in err and "run_in_background" in err


def test_rewake_urgent_and_cursor(rw, clock, capsys):
    watchd.emit("chat", "--- [human chat: e · 12:00 UTC · m1]\nhi", mode="day")
    code, err = run_rewake(["--timeout", "5"], capsys)
    assert code == 2 and "URGENT" in err
    assert inbox.get_cursor() > 0
    assert not (rw / "inbox.waiter").exists()


def test_rewake_timeout_heartbeat(rw, clock, capsys):
    code, err = run_rewake(["--timeout", "0.1"], capsys)
    assert code == 2 and "heartbeat" in err and "no unread" not in err
    assert err.count("\n") == 1


def test_rewake_sleep_mode_silent(rw, clock, capsys):
    (rw / "mode").write_text("sleep")
    watchd.emit("parts", "NEW lean-1", mode="sleep")
    code, err = run_rewake(["--timeout", "0.1"], capsys)
    assert code == 0 and err == ""
    assert inbox.get_cursor() == 0


def test_rewake_sleep_mode_urgent_wakes(rw, clock, capsys):
    (rw / "mode").write_text("sleep")
    watchd.emit("chat", "HUMAN @mali go", mode="sleep", urgent=True)
    code, err = run_rewake(["--timeout", "5"], capsys)
    assert code == 2 and "URGENT" in err


def test_rewake_mode_heartbeat_caps_timeout(rw, clock, capsys, monkeypatch):
    monkeypatch.setitem(inbox.HEARTBEATS, "day", 0.1)
    code, err = run_rewake(["--timeout", "100"], capsys)
    assert code == 2 and "heartbeat" in err


def test_rewake_superseded_waiter_silent_and_cursor_untouched(rw, clock, capsys):
    def take_over() -> None:  # while the old waiter sleeps, a newer one takes the lock and an event lands
        (rw / "inbox.waiter").write_text("99999 1.0")
        watchd.emit("chat", "--- [human chat: e · 12:00 UTC · m1]\nhi", mode="day")

    clock.on_sleep = take_over
    assert inbox.rewake(["--timeout", "30"], stdin=io.StringIO("")) == 0
    assert clock.on_sleep is None and capsys.readouterr().err == ""
    assert inbox.get_cursor() == 0
    assert (rw / "inbox.waiter").read_text() == "99999 1.0"  # the old one did not delete the new lock


def test_stophook_v2_checks_watchd(box, monkeypatch, capsys):
    from principia import stophook
    monkeypatch.setattr(stophook, "V2_FLAG", box / "watcher-v2")
    monkeypatch.setattr(stophook, "OPT_OUT", box / "no-watch")
    monkeypatch.setattr(stophook, "watcher_alive", lambda: True)
    monkeypatch.setattr(stophook.sys, "stdin", io.StringIO("{}"))
    assert stophook.main([]) == 0  # v1: watch alive
    (box / "watcher-v2").write_text("")
    monkeypatch.setattr(stophook.sys, "stdin", io.StringIO("{}"))
    assert stophook.main([]) == 2 and "./p watchd" in capsys.readouterr().err
    (box / "watchd.pid").write_text(str(os.getpid()))
    monkeypatch.setattr(stophook.sys, "stdin", io.StringIO("{}"))
    assert stophook.main([]) == 0


def test_render_previews_own_human_posts(monkeypatch):
    from principia import config, inbox
    monkeypatch.setattr(inbox.watchd, "daemon_alive", lambda: True)
    u = config.get().user
    ev = [{"ts": 0, "kind": "chat", "urgent": False, "text": f"--- [human chat: {u} · 18:14 UTC · abc]\nbig reveal guys its me"},
          {"ts": 0, "kind": "chat", "urgent": False, "text": "--- [human chat: someone · 18:15 UTC · def]\nhello"}]
    out = inbox.render(ev)
    assert "you (human chat 00:00): big reveal guys its me" in out
    assert "hello" not in out


# ---------------------------------------------------------------- resource alerts (disk / swap)


def test_resource_alerts_fire_and_rate_limit(box, monkeypatch):
    monkeypatch.setattr(watchd, "_last_alert", {})
    monkeypatch.setattr(watchd.guard, "free_gb", lambda p: 0.6)
    monkeypatch.setattr(watchd, "swap_used_gb", lambda: 7.5)
    assert watchd.check_resources(now=1000.0, path="/x") == 2
    ev = events(box)
    assert [e["kind"] for e in ev] == ["resource", "resource"] and all(e["urgent"] for e in ev)
    assert ev[0]["text"].startswith("URGENT: free disk 0.60 GB < 1 GB") and "swap used 7.5 GB" in ev[1]["text"]
    assert watchd.check_resources(now=1000.0 + 899) == 0                 # once per 15 min per kind
    assert watchd.check_resources(now=1000.0 + 900) == 2
    monkeypatch.setattr(watchd.guard, "free_gb", lambda p: 40.0)
    monkeypatch.setattr(watchd, "swap_used_gb", lambda: 0.3)
    assert watchd.check_resources(now=99999.0) == 0                       # healthy: silent


def test_swap_parse(monkeypatch):
    out = "total = 9216.00M  used = 8123.50M  free = 1092.50M  (encrypted)\n"
    monkeypatch.setattr(watchd.sys, "platform", "darwin")
    monkeypatch.setattr(watchd.subprocess, "run", lambda *a, **k: type("R", (), {"stdout": out})())
    assert abs(watchd.swap_used_gb() - 8123.5 / 1024) < 1e-9


def test_inbox_local_clock_bell_tower():
    """The inbox header carries the user's local time and part of day (user, 20 Dec: 'a bell-tower clock')."""
    import time as _time

    from principia import inbox as _inbox

    for hour, part in ((0, "night"), (7, "morning"), (13, "afternoon"), (18, "evening"), (23, "night")):
        s = _inbox.local_clock(_time.mktime((2026, 12, 20, hour, 5, 0, 0, 0, -1)))
        assert s.startswith("Sun ") and s.endswith(", " + part), s
        assert (" AM " in s) == (hour < 12), s
