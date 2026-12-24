"""#527: an interactive read survives Principia's "D1 DB is overloaded" HTTP 500s with a short, bounded backoff."""

import email.message
import http.server
import json
import threading
import time
import urllib.error
from collections.abc import Callable, Iterator
from typing import Any

import pytest

from principia import api, leanfiles, notefetch
from principia import http as phttp

NOTE = {"id": "n-abcdef123456", "title": "T", "body": "the body", "errata": []}


@pytest.fixture
def slept(monkeypatch: pytest.MonkeyPatch) -> list[float]:
    """Record sleeps instead of taking them (http.request's own 2 s retry included)."""
    got: list[float] = []
    monkeypatch.setattr(time, "sleep", got.append)
    return got


@pytest.fixture
def server(monkeypatch: pytest.MonkeyPatch) -> Iterator[Callable[[int], list[str]]]:
    """server(n): a fake Principia whose first n GETs are 500s, then NOTE. Returns the list of requested paths."""
    fails = [0]
    seen: list[str] = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            seen.append(self.path)
            fails[0] -= 1
            ok = fails[0] < 0
            self.send_response(200 if ok else 500)
            self.end_headers()
            self.wfile.write(json.dumps(NOTE).encode() if ok else b"D1 overloaded")

        def log_message(self, format: str, *args: object) -> None:
            pass

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, args=(0.05,), daemon=True).start()
    monkeypatch.setenv("no_proxy", "*")
    monkeypatch.setattr(
        api, "_api", lambda: f"http://127.0.0.1:{srv.server_address[1]}"
    )

    def start(n: int) -> list[str]:
        fails[0] = n
        return seen

    yield start
    srv.shutdown()
    srv.server_close()


def err(code: int, retry_after: str | None = None) -> urllib.error.HTTPError:
    headers = email.message.Message()
    if retry_after:
        headers["Retry-After"] = retry_after
    return urllib.error.HTTPError("https://x/api", code, "busy", headers, None)


def raiser(*errors: Exception) -> Callable[[], str]:
    left = list(errors)

    def fn() -> str:
        if left:
            raise left.pop(0)
        return "ok"

    return fn


def test_note_command_retries_a_500(
    server: Callable[[int], list[str]],
    slept: list[float],
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Any,
) -> None:
    monkeypatch.setattr(notefetch, "CACHE", str(tmp_path))
    seen = server(2)  # both tries of the first http.request fail, the next one answers
    notefetch.cmd_note([NOTE["id"]])
    out = capsys.readouterr()
    assert "the body" in out.out
    assert "HTTP 500 (server overloaded?); retrying in 5 s" in out.err
    assert slept == [2, 5] and len(seen) == 3


def test_note_command_backs_off_under_two_minutes_in_all(
    slept: list[float], monkeypatch: pytest.MonkeyPatch, tmp_path: Any
) -> None:
    """Endpoint and page-scan fallback share one budget."""
    for name, rel in (("CACHE", ""), ("INDEX", "i.json"), ("CHANNELS", "c.json")):
        monkeypatch.setattr(notefetch, name, str(tmp_path / rel))

    def down(*a: object, **k: object) -> None:
        raise err(500)

    monkeypatch.setattr(api, "note", down)
    monkeypatch.setattr(api, "notes_channels", down)
    with pytest.raises(urllib.error.HTTPError):
        notefetch.cmd_note([NOTE["id"]])
    assert 0 < sum(slept) <= phttp.INTERACTIVE_BUDGET < 120


def test_retry_after_is_honoured_or_given_up_on(slept: list[float]) -> None:
    assert phttp.interactive(raiser(err(429, "20"))) == "ok"
    assert slept == [20]
    with pytest.raises(urllib.error.HTTPError):  # longer than a person should wait
        phttp.interactive(raiser(err(503, "500")))
    assert slept == [20]


def test_lean_get_retries_when_every_path_is_busy(
    slept: list[float], monkeypatch: pytest.MonkeyPatch, tmp_path: Any
) -> None:
    calls: list[str] = []

    def text(path: str) -> bytes:
        calls.append(path)
        if len(calls) <= 3:  # indexed path and both ledger roots
            raise err(500)
        return b"theorem t : True := trivial"

    monkeypatch.setattr(leanfiles, "_fetch_text", text)
    monkeypatch.setattr(leanfiles, "cache_dir", lambda: tmp_path)
    got = leanfiles.fetch({"path": "Collatz/X/abc.lean", "sha": "s1"})
    assert got.read_bytes().startswith(b"theorem")
    assert slept == [5]
