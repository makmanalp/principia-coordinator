"""litkit/net.py: a dead first address must not stall a request (23 Dec: the nightly sync hung 60 s per request on one
broken Cloudflare IPv6 address). No real network: the dead address is a socket that never becomes writable."""

import errno
import http.server
import socket
import threading
import time
from collections.abc import Iterator
from typing import Any

import pytest

from principia import http as phttp
from principia import lit
from principia.litkit import net, snapshot_db

DEAD = "2001:db8::dead"  # documentation prefix; never really contacted
_socket = socket.socket


class BlackHole:
    """A socket whose connect never finishes: one end of a socketpair with a full buffer is never writable."""

    def __init__(self) -> None:
        self.a, self.b = socket.socketpair()
        self.a.setblocking(False)
        try:
            while True:
                self.a.send(b"x" * 65536)
        except BlockingIOError:
            pass
        self.timeout: float | None = None

    def connect(
        self, addr: object
    ) -> None:  # the blocking path (stock socket.create_connection)
        time.sleep(min(self.timeout or 15, 15))
        raise TimeoutError("timed out")

    def connect_ex(self, addr: object) -> int:
        return errno.EINPROGRESS

    def settimeout(self, t: float | None) -> None:
        self.timeout = t

    def setblocking(self, flag: bool) -> None:
        pass

    def fileno(self) -> int:
        return self.a.fileno()

    def close(self) -> None:
        self.a.close()
        self.b.close()


class FakeSocket(_socket):
    def __new__(cls, family: int = -1, *args: Any, **kwargs: Any) -> Any:
        if family == socket.AF_INET6:
            return BlackHole()
        return super().__new__(cls)


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self) -> None:
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"ok")

    def log_message(self, format: str, *args: object) -> None:
        pass


@pytest.fixture
def port() -> Iterator[int]:
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, args=(0.05,), daemon=True).start()
    yield srv.server_address[1]
    srv.shutdown()
    srv.server_close()


def resolve(monkeypatch: pytest.MonkeyPatch, port: int, *hosts: str) -> None:
    def gai(host: str, p: object, *args: object, **kwargs: object) -> list[Any]:
        return [
            (socket.AF_INET6, socket.SOCK_STREAM, 6, "", (h, port, 0, 0))
            if ":" in h
            else (socket.AF_INET, socket.SOCK_STREAM, 6, "", (h, port))
            for h in hosts
        ]

    monkeypatch.setattr(socket, "getaddrinfo", gai)
    monkeypatch.setattr(socket, "socket", FakeSocket)
    monkeypatch.setenv("no_proxy", "*")


def fetch_http(url: str) -> bytes:
    return phttp.request(url)[0]


def fetch_lit(url: str) -> bytes:
    return lit.fetch(url)


def fetch_urlopen(url: str) -> bytes:
    with net.urlopen(url) as r:
        return r.read()


@pytest.mark.parametrize("get", [fetch_http, fetch_lit, fetch_urlopen])
def test_dead_first_address_is_skipped_quickly(
    monkeypatch: pytest.MonkeyPatch, port: int, get: Any
) -> None:
    resolve(monkeypatch, port, DEAD, "127.0.0.1")
    t = time.monotonic()
    assert get(f"http://site.invalid:{port}/x") == b"ok"
    assert time.monotonic() - t < 5


def test_all_dead_gives_up_at_connect_timeout_not_read_timeout(
    monkeypatch: pytest.MonkeyPatch, port: int
) -> None:
    resolve(monkeypatch, port, DEAD)
    monkeypatch.setattr(net, "CONNECT_TIMEOUT", 0.2)
    t = time.monotonic()
    with pytest.raises(TimeoutError):
        net.create_connection(("site.invalid", port), timeout=60)
    assert time.monotonic() - t < 5


def test_read_timeout_is_the_callers(
    monkeypatch: pytest.MonkeyPatch, port: int
) -> None:
    resolve(monkeypatch, port, "127.0.0.1")
    s = net.create_connection(("site.invalid", port), timeout=60)
    assert s.gettimeout() == 60
    s.close()


def test_families_are_interleaved() -> None:
    infos = [(6, "a"), (6, "b"), (6, "c"), (4, "d"), (4, "e")]
    assert [i[1] for i in net._interleave(infos)] == ["a", "d", "b", "e", "c"]


def test_tls_checks_and_sni_are_stock() -> None:
    conn = net.HTTPSConnection("example.invalid")
    ctx = conn._context  # ty: ignore[missing-attribute]
    assert ctx.check_hostname and ctx.verify_mode.name == "CERT_REQUIRED"


def test_snapshot_download_skips_a_dead_first_address(
    monkeypatch: pytest.MonkeyPatch, port: int, tmp_path: Any
) -> None:
    """#517: the standalone release asset has its own connect guard."""
    resolve(monkeypatch, port, DEAD, "127.0.0.1")
    monkeypatch.setattr(snapshot_db, "CONNECT_TIMEOUT", 0.2)
    t = time.monotonic()
    out = tmp_path / "f"
    snapshot_db.download(f"http://site.invalid:{port}/x", str(out))
    assert out.read_bytes() == b"ok"
    assert time.monotonic() - t < 5
