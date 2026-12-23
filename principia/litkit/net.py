"""urllib with a short connect timeout per address and IPv4/IPv6 racing ("happy eyeballs").

`socket.create_connection` tries the addresses one after another and waits the whole request timeout on each, so one
dead address (a broken IPv6 route) costs 60 s per request. Here the attempts are staggered by STAGGER seconds with the
address families interleaved, each gets at most CONNECT_TIMEOUT seconds, and the first that connects wins. The caller's
timeout then applies to the TLS handshake and reads, as before. TLS checks and SNI are those of http.client.

`urlopen` and `build_opener` are drop-in for the urllib.request ones. Standard library only.
"""

import errno
import http.client
import os
import selectors
import socket
import time
import urllib.request
from typing import Any

CONNECT_TIMEOUT = 4.0  # per address
STAGGER = 0.3  # start the next address if the earlier ones have not connected yet
_DEFAULT: Any = getattr(socket, "_GLOBAL_DEFAULT_TIMEOUT")
_PENDING = {
    errno.EINPROGRESS,
    errno.EWOULDBLOCK,
    errno.EAGAIN,
    getattr(errno, "WSAEWOULDBLOCK", -1),
}


def _interleave(infos: list[Any]) -> list[Any]:
    """Alternate the address families, keeping the resolver's order within each and its first family first."""
    by_family: dict[int, list[Any]] = {}
    for info in infos:
        by_family.setdefault(info[0], []).append(info)
    queues = list(by_family.values())
    out: list[Any] = []
    for i in range(max(map(len, queues), default=0)):
        out += [q[i] for q in queues if i < len(q)]
    return out


def create_connection(
    address: tuple[str, int],
    timeout: Any = _DEFAULT,
    source_address: tuple[str, int] | None = None,
) -> socket.socket:
    """Like socket.create_connection, but no single address can hold the caller up."""
    host, port = address
    queue = _interleave(socket.getaddrinfo(host, port, 0, socket.SOCK_STREAM))
    limit = CONNECT_TIMEOUT
    if isinstance(timeout, (int, float)) and timeout > 0:
        limit = min(limit, timeout)
    last: OSError = OSError("getaddrinfo returns an empty list")
    pending: dict[Any, float] = {}  # socket -> deadline
    next_start = 0.0
    won: socket.socket | None = None
    sel = selectors.DefaultSelector()

    def drop(s: socket.socket) -> None:
        sel.unregister(s)
        del pending[s]
        s.close()

    try:
        while won is None and (queue or pending):
            now = time.monotonic()
            if queue and (not pending or now >= next_start):
                af, kind, proto, _, addr = queue.pop(0)
                next_start = now + STAGGER
                s = None
                try:
                    s = socket.socket(af, kind, proto)
                    s.setblocking(False)
                    if source_address:
                        s.bind(source_address)
                    code = s.connect_ex(addr)
                    if code == 0:
                        won = s
                    elif code in _PENDING:
                        sel.register(s, selectors.EVENT_WRITE)
                        pending[s] = now + limit
                    else:
                        raise OSError(code, os.strerror(code))
                except OSError as e:
                    last = e
                    next_start = now
                    if s is not None:
                        s.close()
                continue
            wake = min([*pending.values(), *([next_start] if queue else [])])
            for key, _ in sel.select(max(0.0, wake - now)):
                s = key.fileobj
                assert isinstance(s, socket.socket)
                code = s.getsockopt(socket.SOL_SOCKET, socket.SO_ERROR)
                if code == 0:
                    sel.unregister(s)
                    del pending[s]
                    won = s
                    break
                last = OSError(code, os.strerror(code))
                drop(s)
                next_start = 0.0
            now = time.monotonic()
            for s, deadline in list(pending.items()):
                if now >= deadline:
                    last = TimeoutError("timed out")
                    drop(s)
    finally:
        for s in list(pending):
            drop(s)
        sel.close()
    if won is None:
        raise last
    won.settimeout(socket.getdefaulttimeout() if timeout is _DEFAULT else timeout)
    return won


class HTTPConnection(http.client.HTTPConnection):
    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self._create_connection = create_connection


class HTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self._create_connection = create_connection


class _HTTPHandler(urllib.request.HTTPHandler):
    def http_open(self, req: urllib.request.Request) -> http.client.HTTPResponse:
        return self.do_open(HTTPConnection, req)


class _HTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req: urllib.request.Request) -> http.client.HTTPResponse:
        return self.do_open(
            HTTPSConnection, req, context=getattr(self, "_context", None)
        )


def build_opener() -> urllib.request.OpenerDirector:
    """urllib.request.build_opener() (default handlers, proxies included) with the connections above."""
    return urllib.request.build_opener(_HTTPHandler, _HTTPSHandler)


_OPENER = build_opener()


def urlopen(req: str | urllib.request.Request, timeout: float = 60) -> Any:
    return _OPENER.open(req, timeout=timeout)
