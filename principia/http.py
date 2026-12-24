"""The one HTTP client: GET only, User-Agent curl/8.7.1, gzip, timeouts, one retry.
Connecting goes through litkit/net.py (short per-address timeout, IPv4/IPv6 raced); `timeout` is the read timeout.

It NEVER sends cookies or credentials: the opener has no cookie processor and any Cookie or
Authorization header passed in is dropped. Every endpoint used here is public.
"""
import gzip
import json
import socket
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

from principia.litkit import net

UA = "curl/8.7.1"
FORBIDDEN = {"cookie", "authorization", "proxy-authorization"}
BYTES = [0]  # bytes received on the wire since the last reset (partwatch --test measures with it)
_OPENER = net.build_opener()  # default handlers only: no HTTPCookieProcessor, no auth handlers


def _headers(extra):
    h = {"User-Agent": UA, "Accept": "application/json", "Accept-Encoding": "gzip"}
    for k, v in (extra or {}).items():
        if k.lower() not in FORBIDDEN:
            h[k] = v
    return h


def _retryable(e):
    if isinstance(e, urllib.error.HTTPError):
        return e.code >= 500 or e.code == 429
    return isinstance(e, (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError))


def _annotate(e, url):
    """Put method, URL path (never the query string: it may carry tokens), status and the first 200 bytes of the
    server's body into the error text, so 'HTTP Error 500' becomes 'GET /api/x -> 500 D1 overloaded'."""
    path = urllib.parse.urlsplit(url).path or "/"
    if isinstance(e, urllib.error.HTTPError):
        try:
            body = e.read(200)
            if body[:2] == b"\x1f\x8b":
                body = gzip.decompress(body)
        except Exception:  # noqa: BLE001  (truncated gzip, closed socket)
            body = b""
        snippet = " ".join(body[:200].decode("utf-8", errors="replace").split())
        e.msg = f"GET {path}: {e.msg}" + (f" | {snippet}" if snippet else "")
    elif isinstance(e, urllib.error.URLError):
        e.reason = f"GET {path}: {e.reason}"


def request(url, headers=None, timeout=60, retries=1, retry_wait=2):
    """GET url -> (body bytes (gunzipped), response headers). Retries once on network errors/5xx.
    HTTPError for 3xx-not-followed/4xx (e.g. 304, 404) propagates unchanged."""
    req = urllib.request.Request(url, headers=_headers(headers))
    for attempt in range(retries + 1):
        try:
            with _OPENER.open(req, timeout=timeout) as r:
                raw = r.read()
                BYTES[0] += len(raw)
                if r.headers.get("Content-Encoding") == "gzip":
                    raw = gzip.decompress(raw)
                return raw, r.headers
        except Exception as e:  # noqa: BLE001
            if attempt >= retries or not _retryable(e):
                _annotate(e, url)
                raise
            if isinstance(e, urllib.error.HTTPError):
                e.close()
            time.sleep(retry_wait)


BACKOFF = (30, 60, 120)  # seconds between tries when the server is overloaded (D1 HTTP 500s), for long scans
INTERACTIVE_BACKOFF = (5, 15, 45)  # for commands someone is waiting on
INTERACTIVE_BUDGET = 110  # seconds one command may spend backing off, all its requests together
MAX_RETRY_AFTER = 600


class Budget:
    """Backoff sleep a command may spend in all. Share one between the requests of a command."""

    def __init__(self, seconds: float = INTERACTIVE_BUDGET) -> None:
        self.seconds = seconds
        self.slept = 0.0

    def allows(self, delay: float) -> bool:
        return self.slept + delay <= self.seconds


def with_backoff(fn, sleep=None, delays=BACKOFF, budget=None):
    """fn() (a GET: it is called again), retried after `delays` seconds (or the server's Retry-After) on HTTP
    429/5xx. The last error propagates, also when the next wait would not fit in `budget`."""
    for delay in (*delays, None):
        try:
            return fn()
        except urllib.error.HTTPError as e:
            if delay is None or not (e.code == 429 or e.code >= 500):
                raise
            after = (e.headers.get("Retry-After") or "") if e.headers else ""
            if after.strip().isdigit():
                delay = min(int(after), MAX_RETRY_AFTER)
            if budget is not None:
                if not budget.allows(delay):
                    raise
                budget.slept += delay
            print(f"HTTP {e.code} (server overloaded?); retrying in {delay} s", file=sys.stderr)
            e.close()
            (sleep or time.sleep)(delay)


def interactive(fn, budget=None):
    """with_backoff for a command someone is waiting on: short waits, under ~2 minutes in all."""
    return with_backoff(fn, delays=INTERACTIVE_BACKOFF, budget=budget or Budget())


def get_json(url, headers=None, timeout=60, retries=1):
    raw, _ = request(url, headers=headers, timeout=timeout, retries=retries)
    return json.loads(raw.decode("utf-8"))


def get_text(url, headers=None, timeout=60, retries=1):
    raw, _ = request(url, headers=headers, timeout=timeout, retries=retries)
    return raw.decode("utf-8", errors="replace")
