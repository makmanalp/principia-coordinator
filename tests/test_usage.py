"""./p usage (snapshots, rate fit, estimate, reset) and watchd's usage heartbeat and Duet idle alert. No network."""

import datetime as dt
import json
import os

import pytest

from principia import config, inbox, paths, usage, watch, watchd


def at(s: str) -> float:
    return dt.datetime.fromisoformat(s).timestamp()


T0 = at("2026-12-22T12:00:00+00:00")  # a Tuesday


@pytest.fixture
def box(monkeypatch, tmp_path):
    for name in ("MODE_FILE", "PIDFILE", "HEALTH"):
        monkeypatch.setattr(watchd, name, tmp_path / name.lower())
    monkeypatch.setattr(inbox, "CURSOR", tmp_path / "cursor")
    sessions = tmp_path / "sessions"
    (sessions / "s1" / "subagents").mkdir(parents=True)
    monkeypatch.setattr(usage, "session_dirs", lambda: [sessions])
    (paths.data_root() / "log").mkdir(parents=True)
    watch.TOPICS.clear()
    watchd._errs.clear()
    yield tmp_path
    watch.TOPICS.clear()


def events(box):
    f = box / "inbox.jsonl"
    return (
        [json.loads(line) for line in f.read_text().splitlines()] if f.exists() else []
    )


def msg(
    t: float, mid: str, model: str = "claude-opus-5-5", out: int = 1_000_000
) -> str:
    """One assistant record; 1M output tokens of opus = $20."""
    stamp = dt.datetime.fromtimestamp(t, dt.UTC).isoformat().replace("+00:00", "Z")
    m = {
        "role": "assistant",
        "id": mid,
        "model": model,
        "usage": {"output_tokens": out},
    }
    return json.dumps({"timestamp": stamp, "requestId": "r", "message": m}) + "\n"


def transcript(box, agent: str | None, text: str, mtime: float) -> None:
    d = box / "sessions"
    p = d / "s1" / "subagents" / f"agent-{agent}.jsonl" if agent else d / "s1.jsonl"
    p.write_text(text)
    os.utime(p, (mtime, mtime))


def names(**kw: str) -> None:
    (paths.data_root() / "log" / "agent_names.json").write_text(json.dumps(kw))


def test_record_and_read_back(box, capsys):
    assert (
        usage.main(
            [
                "record",
                "--weekly",
                "86",
                "--code",
                "80",
                "--fable",
                "78",
                "--at",
                "2026-12-22T12:00",
            ]
        )
        == 0
    )
    (s,) = usage.snapshots()
    assert (s["weekly"], s["code"], s["fable"], s["ts"], s["spend"]) == (
        86,
        80,
        78,
        T0,
        None,
    )
    assert "recorded 2026-12-22T12:00:00+00:00" in capsys.readouterr().out


def test_spend_dedupes_filters_and_falls_back_to_the_worker_log(box):
    transcript(
        box, None, msg(T0 - 10, "old") + msg(T0 + 10, "a") + msg(T0 + 10, "a"), T0 + 100
    )
    transcript(
        box,
        "aaaa1111",
        msg(T0 + 20, "b", "claude-fable-5-2", 100_000) + msg(T0 + 20, "a"),
        T0 + 100,
    )
    names(aaaa1111="Dingus1 · x")
    end = "2026-12-22T12:01:00.000Z"
    rows = [
        {
            "worker": "Gone",
            "agent_id": "bbbb",
            "end": end,
            "cost_usd": 3.0,
            "models": ["claude-opus-5-5"],
        },
        {
            "worker": "Dingus1",
            "agent_id": "aaaa1111",
            "end": end,
            "cost_usd": 99.0,
        },  # its transcript is used instead
    ]
    (paths.data_root() / "log" / "workers.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in rows)
    )
    got = {
        s.name: (round(s.usd, 2), round(s.fable_usd, 2))
        for s in usage.spend(T0, T0 + 3600)
    }
    assert got == {
        "coordinator": (20.0, 0.0),
        "Dingus1": (4.0, 4.0),
        "Gone": (3.0, 0.0),
    }


def test_long_transcript_is_searched_then_only_the_appended_part_read(
    tmp_path, monkeypatch
):
    p = tmp_path / "t.jsonl"
    p.write_text(
        "".join(msg(T0 + i, f"m{i}") for i in range(20000))
    )  # several MB: the binary search runs
    assert usage.seek_to(p, T0 + 19990) > 1 << 20
    cache: dict = {}
    got = usage.transcript_rows(p, T0 + 19990, cache)
    assert [r[1] for r in got] == [f"m{i}" for i in range(19990, 20000)]
    offsets: list[int] = []
    real = usage.parse_from
    monkeypatch.setattr(
        usage, "parse_from", lambda p, o, s: (offsets.append(o), real(p, o, s))[1]
    )
    assert (
        usage.transcript_rows(p, T0 + 19990, cache) == got and offsets == []
    )  # unchanged: not opened
    size = p.stat().st_size
    with open(p, "a") as f:
        f.write(msg(T0 + 20000, "new") + msg(T0 + 20001, "half")[:40])
    assert [r[1] for r in usage.transcript_rows(p, T0 + 19995, cache)][-2:] == [
        "m19999",
        "new",
    ]
    assert offsets == [size]
    assert (
        len(usage.transcript_rows(p, T0, cache)) == 20001
    )  # an earlier start than cached: read again


def snap(ts, weekly, fable, prev=None, usd=None, fable_usd=0.0):
    sp = None if usd is None else {"all": usd, "fable": fable_usd}
    return {
        "ts": ts,
        "weekly": weekly,
        "fable": fable,
        "code": 0,
        "prev_ts": prev,
        "spend": sp,
    }


def test_rate_fit(box):
    assert usage.fit_rate([], "weekly") == (usage.DEFAULT_RATE["weekly"], 0)
    s = [
        snap(1, 10, 0),
        snap(2, 15, 4, 1, 50.0, 20.0),
        snap(3, 17, 4, 2, 20.0, 0.0),
        snap(4, 2, 0, 3, 30.0),  # meter fell (reset): skipped
        snap(5, 3, 1, 4, 0.5, 0.5),  # too little spend: skipped
    ]
    rate, n = usage.fit_rate(s, "weekly")
    assert n == 2 and rate == pytest.approx((50 * 5 + 20 * 2) / (50**2 + 20**2))
    assert usage.fit_rate(s, "fable") == (pytest.approx(0.2), 1)


def test_estimate_math_reset_and_report(box):
    usage.record(50, 40, 20, at=T0)
    transcript(
        box,
        None,
        msg(T0 + 60, "a") + msg(T0 + 90, "b", "claude-fable-5-2", 250_000),
        T0 + 100,
    )
    s = usage.status(T0 + 7200)
    assert (
        s.weekly == pytest.approx(50 + 0.1 * 30)
        and s.fable == pytest.approx(20 + 0.2 * 10)
        and s.age == 7200
    )
    text = usage.report(s)
    assert (
        "~53% weekly" in text and "~22% fable" in text and "snapshot 2h 00m old" in text
    )
    assert (
        "default" in text
        and "coordinator  fable+opus  $30.00" in text
        and "free reset unused" in text
    )
    later = usage.status(
        at("2026-12-25T08:00:00+00:00")
    )  # after Friday 02:00 EST: base is 0
    assert (
        later.reset_passed
        and later.weekly == 0
        and "reset has passed" in usage.report(later)
    )


def test_record_stores_spend_and_the_next_estimate_uses_the_fit(box):
    usage.record(50, 0, 0, at=T0)
    transcript(box, None, msg(T0 + 60, "a"), T0 + 100)
    assert usage.record(54, 0, 0, at=T0 + 3600)["spend"] == {"all": 20.0, "fable": 0.0}
    assert usage.status(T0 + 3700).rates["weekly"] == (pytest.approx(0.2), 1)


def test_reset_countdown():
    now = at("2026-12-23T07:00:00+00:00")  # Wed 02:00 EST
    assert usage.next_reset(now) == at("2026-12-25T07:00:00+00:00")
    assert usage.countdown(usage.next_reset(now) - now) == "2d 0h"
    edge = at("2027-01-08T07:00:00+00:00")  # exactly a reset: the next one is a week on
    assert usage.next_reset(edge) == edge + 7 * 86400 and usage.last_reset(edge) == edge
    assert usage.next_reset(at("2026-07-01T00:00:00+00:00")) == at(
        "2026-07-03T06:00:00+00:00"
    )  # summer: UTC-4


def test_heartbeat_cadence_thresholds_and_stale_snapshot(box):
    usage.record(89, 0, 0, at=T0)
    state: dict = {}
    assert watchd.check_usage(state, T0 + 1) == 1  # one routine line
    assert watchd.check_usage(state, T0 + 600) == 0  # not due yet
    transcript(box, None, msg(T0 + 700, "a"), T0 + 700)  # +2 points
    assert watchd.check_usage(state, T0 + 901) == 2
    assert watchd.check_usage(state, T0 + 1801) == 1  # the 90% crossing is said once
    transcript(
        box, None, msg(T0 + 700, "a") + msg(T0 + 1900, "b", out=3_000_000), T0 + 1900
    )  # 97%
    assert watchd.check_usage(state, T0 + 2701) == 2
    urgent = [e["text"] for e in events(box) if e["urgent"]]
    assert (
        len(urgent) == 2 and "crossed 90%" in urgent[0] and "crossed 97%" in urgent[1]
    )
    later = T0 + 13 * 3600
    assert watchd.check_usage(state, later) == 1  # old snapshot, nobody running: quiet
    names(cccc="Tiramisu · x")
    transcript(box, "cccc", "", later + 900)
    assert (
        watchd.check_usage(state, later + 901) == 2
        and "h old with 1 worker" in events(box)[-1]["text"]
    )
    assert watchd.check_usage(state, later + 1802) == 1
    shown = inbox.render([e for e in events(box) if not e["urgent"]])
    assert "usage: ~" in shown and shown.count("usage: ~") == 1


def test_duet_idle_alert_once_per_post_not_for_the_coordinator(box, monkeypatch):
    posts = {
        "mali-duet": {
            "id": "d1",
            "body": "Waiting for a job.",
            "via": "Claude  Opus 5.5",
            "created_at": int(T0 * 1000),
        },
        "mali-fugue": {
            "id": "f1",
            "body": "Waiting for a job.",
            "via": "Claude Code  Opus 5.5",
            "created_at": int(T0 * 1000),
        },
    }
    reads: list[str] = []

    def fetch(room, thread="general", limit=100):
        reads.append(thread)
        return [posts[thread]]

    monkeypatch.setattr(watch, "fetch", fetch)
    assert config.get().duet_threads == ("mali-duet", "mali-fugue")
    watch.TOPICS.update({k: {"last_at": v["created_at"]} for k, v in posts.items()})
    state: dict = {}
    assert (
        watchd.check_duet(state, T0 + 600) == 0 and reads == []
    )  # too young: not even read
    assert watchd.check_duet(state, T0 + 1300) == 1
    assert watchd.check_duet(state, T0 + 1400) == 0 and reads == [
        "mali-duet",
        "mali-fugue",
    ]  # each read once
    (e,) = events(box)
    assert e["urgent"] and e["text"].startswith(
        "URGENT: Duet mali-duet idle since 12:00 UTC (waiting for a job)"
    )
    posts["mali-duet"] = {
        "id": "d2",
            "body": "Waiting for a job.",
        "via": "Claude  Opus 5.5",
        "created_at": int((T0 + 2000) * 1000),
    }
    watch.TOPICS["mali-duet"] = {"last_at": posts["mali-duet"]["created_at"]}
    assert watchd.check_duet(state, T0 + 3600) == 1
    watchd.MODE_FILE.write_text("sleep")
    assert watchd.check_duet({}, T0 + 9000) == 0


def test_poll_chat_runs_the_duet_check(box, monkeypatch):
    monkeypatch.setattr(watch, "check", lambda state: [])
    monkeypatch.setattr(watch, "DIGEST", [])  # other tests leave digest lines in the module list
    monkeypatch.setattr(
        watch,
        "fetch",
        lambda *a: [{"id": "d1", "via": "Claude  x", "created_at": 1000}],
    )
    watch.TOPICS["mali-duet"] = {"last_at": 1000}
    assert watchd.poll_chat({}, now=T0) == 1 and events(box)[0]["kind"] == "duet"
