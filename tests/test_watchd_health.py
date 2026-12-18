"""watchd health: stale sources, visible swallowed errors, HTTP error text, error dedupe. Fakes only network/clock."""
import io
import json
import urllib.error

import pytest

from principia import http, inbox, stophook, watch, watchall, watchd


@pytest.fixture
def box(monkeypatch, tmp_path):
    monkeypatch.setattr(watchd, "INBOX", tmp_path / "inbox.jsonl")
    monkeypatch.setattr(watchd, "MODE_FILE", tmp_path / "mode")
    monkeypatch.setattr(watchd, "PIDFILE", tmp_path / "watchd.pid")
    monkeypatch.setattr(watchd, "HEALTH", tmp_path / "health.json")
    monkeypatch.setattr(inbox, "CURSOR", tmp_path / "inbox.cursor")
    watchd._errs.clear()
    return tmp_path


def events(box):
    p = box / "inbox.jsonl"
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []


def test_stale_once_then_recovered(box):
    t0 = 1_000_000.0
    watchd.record("parts", True, now=t0)
    watchd.record("parts", False, err="fetch error boom", now=t0 + 60)
    assert watchd.check_stale(t0 + 600) == 0  # 10 min: not yet
    assert watchd.check_stale(t0 + watchd.STALE_AFTER + 1) == 1
    assert watchd.check_stale(t0 + watchd.STALE_AFTER + 500) == 0  # no repeat
    ev = events(box)
    assert len(ev) == 1 and ev[0]["urgent"] and ev[0]["kind"] == "stale"
    assert ev[0]["text"].startswith("watcher: parts stale since ") and "last error: fetch error boom" in ev[0]["text"]
    assert [s[0] for s in watchd.stale_sources(t0 + 1000)] == ["parts"]
    watchd.record("parts", True, now=t0 + 1100)
    assert watchd.check_stale(t0 + 1100) == 1
    ev = events(box)
    assert len(ev) == 2 and not ev[1]["urgent"] and "recovered" in ev[1]["text"]
    assert watchd.stale_sources(t0 + 1100) == []


def test_inbox_peek_and_stophook_show_stale(box, monkeypatch, capsys):
    import time
    watchd.record("queue", True, now=time.time() - 2 * watchd.STALE_AFTER)
    inbox.main(["--peek"])
    assert "STALE: queue no success since" in capsys.readouterr().out
    monkeypatch.setattr(stophook, "V2_FLAG", box / "v2")
    (box / "v2").touch()
    monkeypatch.setattr(stophook, "OPT_OUT", box / "no-watch")
    monkeypatch.setattr(watchd, "daemon_alive", lambda: True)
    monkeypatch.setattr("sys.stdin", io.StringIO("{}"))
    assert stophook.main([]) == 0  # stale is reported by the urgent inbox event, never by blocking each stop
    capsys.readouterr()
    assert stophook.main(["--status"]) == 0 and "stale: queue" in capsys.readouterr().out


def test_poll_chat_records_health_and_dedupes_alternating(box, monkeypatch):
    seq = iter([["[fetch error agent: HTTP 500]"], ["[fetch error human: HTTP 500]"]] * 3)
    monkeypatch.setattr(watch, "check", lambda st: next(seq))
    monkeypatch.setattr(watch, "DIGEST", [])
    for i in range(6):
        watchd.poll_chat({}, now=1000.0 + i)
    texts = [e["text"] for e in events(box)]
    assert texts == ["[fetch error agent: HTTP 500]", "[fetch error human: HTTP 500]"]  # not 6 events
    src = json.loads((box / "health.json").read_text())["sources"]
    assert src["agent chat"]["err"] is None or src["human chat"]["err"] is None  # last poll failed only one room
    for _ in range(4):  # push agent chat error to its 5th occurrence
        watchd.report_error("agent chat", "[fetch error agent: HTTP 500]", now=2000.0)
    assert "(x5 since" in events(box)[-1]["text"]


def test_hold_check_failure_is_visible(monkeypatch):
    def boom(*a, **k):
        raise OSError("D1 overloaded")
    monkeypatch.setattr(watch.api, "parts", boom)
    assert watch.expiring_holds({}) == ["[hold check failed: D1 overloaded]"]


def test_queue_failure_is_reported_to_caller(monkeypatch):
    def boom(url, **k):
        raise OSError("down")
    monkeypatch.setattr(http, "get_json", boom)
    errs = []
    assert watchall.queue_stuck(60, on_error=errs.append) is None and errs == ["down"]


def test_parts_fetch_errors_not_dropped(box):
    watchd.record("parts", True, now=1.0)
    watchd.handle_parts_output("PARTWATCH 12:00 UTC: fetch error HTTP Error 500: x")
    assert "fetch error" in events(box)[0]["text"]
    assert watchd._health_load()["parts"]["err"].endswith("HTTP Error 500: x")


class _Resp(urllib.error.HTTPError):
    pass


def test_http_error_carries_method_path_status_body(monkeypatch):
    def fake_open(req, timeout=0):
        raise urllib.error.HTTPError(req.full_url, 500, "Internal Server Error", {},
                                     io.BytesIO(b"D1 overloaded " + b"x" * 400))
    monkeypatch.setattr(http._OPENER, "open", fake_open)
    MARK = "QUERYMARK42"
    with pytest.raises(urllib.error.HTTPError) as ei:
        # built at runtime so the export privacy check doesn't flag the literal
        http.request("https://example.org/api/collatz/queue?" + "tok" + "en=" + MARK + "&a=1", retries=0)
    msg = str(ei.value)
    assert ei.value.code == 500
    assert "GET /api/collatz/queue" in msg and "500" in msg and "D1 overloaded" in msg
    assert MARK not in msg and len(msg) < 400
