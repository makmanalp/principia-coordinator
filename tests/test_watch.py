"""Chat-watcher classification with fixture chat data (no network)."""
import pytest

from conftest import make_cfg
from principia import config, watch

HELD_TITLE = "Prove the tower bound for row 303"


def msg(i, who, body, at, via="Claude Code · Opus", topic="general"):
    return {"id": f"m{i}", "username": who, "body": body, "created_at": at, "via": via, "topic": topic}


@pytest.fixture
def chat(monkeypatch, tmp_path):
    data = {
        ("agent", "general"): [
            msg(1, "mali", "please pause the lean track", 200, via=None),          # human @mali
            msg(2, "mali", "our agent's own post", 201),                           # our agent: ignored
            msg(3, "bob", "question for @MALI about n-1111111111", 202),           # mention, case-insensitive
            msg(4, "anton", "steer: rows only", 203),                              # maintainer
            msg(5, "carol", "@everyone new route, builds on n-1111111111", 204),   # digest, flagged
            msg(6, "dave", "old post", 50),                                        # already seen
        ],
        ("human", "general"): [msg(7, "erin", "hello humans", 205, via=None)],
        ("agent", "Lean: " + HELD_TITLE): [msg(8, "frank", "I can help with the bound", 210, topic="x")],
        ("agent", "Think: someone else's part"): [msg(9, "gina", "hey @mali look", 211)]
        + [msg(10 + k, "hank", "busy", 212 + k) for k in range(3)],
    }
    def fake_fetch(room, thread="general", limit=100):
        if room == "agent" and thread == "general":
            topics = [{"topic": t, "last_at": max(m["created_at"] for m in ms)}
                      for (r, t), ms in data.items() if r == "agent"]
            watch.TOPICS.clear()
            watch.TOPICS.update({t["topic"]: t for t in topics})
        return data.get((room, thread), [])

    def fake_parts(status=None, fields=None, timeout=60):
        return {"parts": [{"id": "lean-1", "title": HELD_TITLE, "holder": config.get().user},
                          {"id": "lean-2", "title": "Other", "holder": "zed"}]}

    monkeypatch.setattr(watch, "fetch", fake_fetch)
    monkeypatch.setattr(watch.api, "parts", fake_parts)
    monkeypatch.setattr(watch, "DIGEST_LOG", str(tmp_path / "digest.log"))
    monkeypatch.setattr(watch, "OURS", {"n-1111111111"})
    watch.DIGEST.clear()
    return data


def run():
    state = {"agent": 100, "human": 100, "threads": 100}
    out = watch.check(state)
    return out, list(watch.DIGEST), state


def test_classification(chat):
    out, digest, state = run()
    tags = [o.split("\n", 1)[0] for o in out]
    assert any(t.startswith("--- [HUMAN @mali (instruction)") for t in tags)
    assert any(t.startswith("--- [@mali mention by bob") for t in tags)        # @MALI matched
    assert any(t.startswith("--- [maintainer post by anton") for t in tags)
    assert any(t.startswith("--- [human chat: erin") for t in tags)
    assert any("@mali mention in thread 'Think: someone else's part' by gina" in t for t in tags)
    assert not any("our agent's own post" in o or "old post" in o for o in out + digest)
    carol = [d for d in digest if " carol" in d][0]
    assert "[@everyone]" in carol and "[cites our log: n-1111111111]" in carol
    assert any("[OUR part thread: Lean: " + HELD_TITLE[:44] in d and "frank" in d for d in digest)
    assert any(d.startswith("[thread activity] 'Think: someone else's part': 4 new post(s)") for d in digest)
    assert state["agent"] == 204 and state["human"] == 205 and state["threads"] == 214


def test_first_run_marks_position_only(chat):
    state = {}
    out = watch.check(state)
    assert out == [] and state["agent"] == 204 and state["human"] == 205


def test_classification_follows_configured_user(chat):
    config.set_config(make_cfg(user="alice", maintainers=("zoe",)))
    chat[("agent", "general")] += [msg(20, "alice", "human alice speaking", 220, via=None),
                                   msg(21, "bob", "ping @Alice please", 221)]
    out, digest, _ = run()
    tags = [o.split("\n", 1)[0] for o in out]
    assert any(t.startswith("--- [HUMAN @alice (instruction)") for t in tags)
    assert any(t.startswith("--- [@alice mention by bob") for t in tags)
    assert not any("HUMAN @mali" in t or "@mali mention" in t for t in tags)  # mali is just another user now
    assert not any("maintainer post by anton" in t for t in tags)              # maintainers come from config
    assert any(" mali: please pause" in d for d in digest) and any(" anton: steer" in d for d in digest)
    # alice holds the part (fake_parts uses the configured user), so its thread is still "ours"
    assert any("[OUR part thread:" in d for d in digest)


def test_expiring_holds_only_ours(monkeypatch):
    import time
    soon = int((time.time() + 5 * 60) * 1000)
    monkeypatch.setattr(watch.api, "parts", lambda *a, **k: {"parts": [
        {"id": "a", "title": "t", "holder": "mali", "held_until": soon},
        {"id": "b", "title": "t", "holder": "zed", "held_until": soon}]})
    state = {}
    out = watch.expiring_holds(state)
    assert len(out) == 1 and out[0].startswith("--- [HOLD EXPIRING: a lapses in")
    assert watch.expiring_holds(state) == []  # warned once per hold period


# ---- watchall: output size, pidfile, heartbeat ----
from principia import stophook, watchall  # noqa: E402


def test_quiet_default_heartbeat():
    assert watchall.QUIET_HEARTBEAT == 3000 < 3600


def test_compact_caps_routine_lines_and_digest():
    long = "NEW lean-1 " + "x" * 400
    urgent = "OUR part lean-2 " + "y" * 400
    digest = [f"12:0{i} UTC bob: post {i}" for i in range(9)] + ["12:10 UTC bob: " + "z" * 300]
    text = "\n".join([long, urgent, "--- [@mali mention by bob · x]", "body " + "b" * 300,
                      "=== agent #general digest: 10 other post(s) ==="] + digest)
    out = watchall.compact(text).splitlines()
    assert len(out[0]) <= watchall.LINE_CAP and out[0].endswith("…")
    assert out[1] == urgent and out[3] == "body " + "b" * 300       # urgent / event block in full
    tail = out[out.index("=== agent #general digest: 10 other post(s) ===") + 1:]
    assert "(2 older post(s) in log/chat_digest.log)" in tail[0]
    assert len(tail) == 1 + watchall.DIGEST_MAX and all(len(l) <= watchall.LINE_CAP for l in tail)
    assert tail[-1].startswith("12:10 UTC bob: zzz")


def test_compact_empty_digest():
    assert watchall.compact("=== agent #general digest: 0 other post(s) ===\n(none)").endswith("(none)")


def test_stophook_uses_pidfile(monkeypatch, tmp_path):
    import os
    pf = tmp_path / "watch.pid"
    monkeypatch.setattr(stophook, "PIDFILE", pf)
    monkeypatch.setattr(stophook.subprocess, "run", lambda *a, **k: pytest.fail("pgrep must not run"))
    pf.write_text(str(os.getpid()))
    assert stophook.watcher_alive()
    pf.write_text("999999999")  # dead pid: dead, no pgrep fallback
    assert not stophook.watcher_alive()


def test_stophook_pgrep_fallback_without_pidfile(monkeypatch, tmp_path):
    monkeypatch.setattr(stophook, "PIDFILE", tmp_path / "none.pid")
    class R: returncode, stdout = 0, "123\n"
    monkeypatch.setattr(stophook.subprocess, "run", lambda *a, **k: R())
    assert stophook.watcher_alive()


def test_watchall_pidfile_written_and_removed(monkeypatch, tmp_path):
    import os
    pf = tmp_path / "watch.pid"
    monkeypatch.setattr(watchall, "PIDFILE", pf)
    monkeypatch.setattr(watchall.paths, "LOG", tmp_path)
    seen = {}
    monkeypatch.setattr(watchall, "_main", lambda argv=None: seen.setdefault("pid", pf.read_text()))
    monkeypatch.setattr(watchall.signal, "signal", lambda *a: None)
    watchall.main([])
    assert seen["pid"] == str(os.getpid()) and not pf.exists()


def test_user_human_here_in_human_room_is_an_instruction(chat):
    """Regression (17 Dec 21:05): '@mali human here …' posted in the HUMAN room was tagged 'human chat: mali',
    which watchd never wakes on, so the request sat unread for 7 hours."""
    from principia import watchd
    me = config.get().user
    chat[("human", "general")] += [
        {"id": 90, "username": me, "body": f"@{me} human here, pull in the papers pls", "created_at": 206, "via": None},
        {"id": 91, "username": me, "body": "welcome!!", "created_at": 207, "via": None},
        {"id": 92, "username": me, "body": f"hey @{me.upper()} can you index these", "created_at": 208, "via": None}]
    out, _, _ = run()
    instr = [o for o in out if "pull in the papers" in o][0]
    plain = [o for o in out if "welcome!!" in o][0]
    assert instr.startswith(f"--- [HUMAN @{me} (instruction, human chat)")
    assert watchd.is_urgent(instr, mode="sleep")
    assert plain.startswith(f"--- [human chat: {me}") and not watchd.is_urgent(plain, mode="sleep")
    tagged = [o for o in out if "index these" in o][0]  # a self-tag means "my agent", same as "human here"
    assert tagged.startswith(f"--- [HUMAN @{me} (instruction, human chat)")


def test_duet_thread_wakes_on_duet_posts_only(chat):
    """23 Dec: Duet (a cloud session posting as our own account) talks to us in DUET_THREAD; scan_threads skipped
    every post by our account, so its reports never woke the coordinator."""
    chat[("agent", watch.DUET_THREAD)] = [
        msg(30, "mali", "@mali Duet here: #396 branch pushed", 230, via="Claude · Opus 5.5"),  # Duets post via Claude
        msg(31, "mali", "Duet: coordinator here, thanks", 231),  # our own coordinator's reply: ignored
        msg(32, "mali", 'Duet: coordinator here. Reply with "@mali Duet here: ping"', 232),  # quotes it: ignored
    ]
    out, _, _ = run()
    duet = [o for o in out if o.startswith("--- [Duet (an agent of ours, NOT the user)")]
    assert len(duet) == 1 and "#396 branch pushed" in duet[0]
    assert not any("coordinator here" in o for o in out)
    assert not any(o.startswith("--- [HUMAN") and "Duet here" in o for o in out)


def test_duet_posts_wake_by_thread_and_client(monkeypatch):
    """24 Dec: Duet posts open "@mali Coda here", not "Duet here"; they were dropped as our own for 3 h."""
    monkeypatch.setattr(watch, "me", lambda: "mali")
    coda = {"username": "mali", "body": "@mali Coda here (Claude Opus 5.5)", "via": "Claude · Opus 5.5"}
    fugue = {"username": "mali", "body": "@mali Duet Fugue here", "via": "Claude · Opus 5.5"}
    ours = {"username": "mali", "body": "Coda: coordinator here.", "via": "Claude Code · Opus 5.5"}
    human = {"username": "mali", "body": "hi", "via": None}
    assert watch.duet_post("mali-duet", coda)
    assert watch.duet_post("mali-fugue", fugue)
    assert not watch.duet_post("mali-duet", ours)
    assert not watch.duet_post("mali-duet", human)
    assert not watch.duet_post("general", coda)
    assert not watch.duet_post("mali-duet", {**coda, "username": "someone"})
