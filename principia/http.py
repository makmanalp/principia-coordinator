"""The one HTTP client: GET only, User-Agent curl/8.7.1, gzip, timeouts, one retry.

It NEVER sends cookies or credentials: the opener has no cookie processor and any Cookie or
Authorization header passed in is dropped. Every endpoint used here is public.
"""
import gzip
import json
import socket
import time
import urllib.error
import urllib.request

UA = "curl/8.7.1"
FORBIDDEN = {"cookie", "authorization", "proxy-authorization"}
BYTES = [0]  # bytes received on the wire since the last reset (partwatch --test measures with it)
_OPENER = urllib.request.build_opener()  # default handlers only: no HTTPCookieProcessor, no auth handlers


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
                raise
            if isinstance(e, urllib.error.HTTPError):
                e.close()
            time.sleep(retry_wait)


def get_json(url, headers=None, timeout=60, retries=1):
    raw, _ = request(url, headers=headers, timeout=timeout, retries=retries)
    return json.loads(raw.decode("utf-8"))


def get_text(url, headers=None, timeout=60, retries=1):
    raw, _ = request(url, headers=headers, timeout=timeout, retries=retries)
    return raw.decode("utf-8", errors="replace")
