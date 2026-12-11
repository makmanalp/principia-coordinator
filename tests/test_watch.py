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
