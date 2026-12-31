"""Figshare open-copy resolver (DOI prefix 10.6084/m9.figshare.<id>, backlog #611).

Figshare deposits are public, but OpenAlex often gives no pdf_url for them, so the prior sweep listed them
`no-open-pdf`. The public API answers `GET https://api.figshare.com/v2/articles/<id>` with the article's `files`
(name, mimetype, `download_url`, `is_link_only`). The first PDF file is fetched from its download_url
(ndownloader.figshare.com, which redirects to a signed storage address; redirects are followed by hand and only to
figshare, Amazon S3 or Cloudflare R2 hosts).

Generic User-Agent, no email or credentials. api.figshare.com is paced at 1 s, the download hosts at 2 s (through
principia/pacer.py, so the gaps hold across processes). A 401/403/429, a 5xx or a link-only file is "unreachable":
we never route around it. Same shape as principia/impan.py.
"""

from __future__ import annotations

import json
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Callable
from typing import Any

from principia import pacer
from principia.impan import MAX_PDF, Reply, Unreachable
from principia.litkit import net

PREFIX = "10.6084/m9.figshare."
UA = "research-reader"
API = "https://api.figshare.com/v2/articles/"
GAPS: dict[str, float] = {"api.figshare.com": 1.0}
DOWNLOAD_GAP = 2.0
ALLOWED_SUFFIXES = (
    ".figshare.com",
    ".amazonaws.com",
    ".r2.cloudflarestorage.com",  # where ndownloader redirected on 31 Dec 2026
)

Http = Callable[[str], Reply]
Wait = Callable[[str, float], None]

__all__ = ["Unreachable", "article_id", "fetch_pdf", "is_figshare", "pick_pdf"]


def article_id(ident: str | None) -> str | None:
    """'35306224' from 10.6084/m9.figshare.35306224, its .v1 version DOI, a doi.org URL or a figshare article URL."""
    s = (ident or "").strip().lower()
    m = re.search(r"10\.6084/m9\.figshare\.(\d+)", s)
    if m:
        return m.group(1)
    m = re.search(r"figshare\.com/articles/(?:[^/?#]+/)*(\d+)", s)
    return m.group(1) if m else None


def is_figshare(ident: str | None) -> bool:
    return article_id(ident) is not None


def _allowed(host: str) -> bool:
    return host == "figshare.com" or host.endswith(ALLOWED_SUFFIXES)


def _default_http(url: str) -> Reply:
    """One GET, redirects not followed (each hop is checked against the allowed hosts). Errors are returned."""

    class NoRedirect(urllib.request.HTTPRedirectHandler):
        handler_order = 100

        def redirect_request(
            self, req: Any, fp: Any, code: int, msg: str, headers: Any, newurl: str
        ) -> None:
            raise urllib.error.HTTPError(req.full_url, code, msg, headers, fp)

    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "*/*"})
    opener = net.build_opener()
    opener.add_handler(NoRedirect())
    try:
        with opener.open(req, timeout=90) as r:
            return Reply(
                r.status,
                {k.lower(): v for k, v in r.headers.items()},
                r.read(MAX_PDF + 1),
            )
    except urllib.error.HTTPError as e:
        try:
            return Reply(
                e.code, {k.lower(): v for k, v in (e.headers or {}).items()}, b""
            )
        finally:
            e.close()
    except (urllib.error.URLError, TimeoutError, OSError) as e:
        raise Unreachable(f"network: {type(e).__name__}") from e


def _default_wait(host: str, gap: float) -> None:
    p = pacer.shared()
    if not p.wait(host, gap=gap, deadline=time.time() + gap + 600):
        raise Unreachable(f"{host}: backing off; try again later")


def _get(url: str, http: Http, wait: Wait) -> Reply:
    host = urllib.parse.urlsplit(url).netloc.lower()
    if not _allowed(host):
        raise Unreachable(f"refusing to follow a redirect to {host}")
    wait(host, GAPS.get(host, DOWNLOAD_GAP))
    r = http(url)
    if r.status in (401, 403, 429):
        raise Unreachable(
            f"{host}: HTTP {r.status} (blocked or bot check; not worked around)"
        )
    if r.status >= 500:
        raise Unreachable(f"{host}: HTTP {r.status}")
    return r


def pick_pdf(article: dict[str, Any]) -> str | None:
    """download_url of the article's first downloadable PDF file, else None."""
    for f in article.get("files") or []:
        name = str(f.get("name") or "").lower()
        mime = str(f.get("mimetype") or "").lower()
        if f.get("is_link_only") or not f.get("download_url"):
            continue
        if name.endswith(".pdf") or mime == "application/pdf":
            return str(f["download_url"])
    return None


def fetch_pdf(ident: str, http: Http | None = None, wait: Wait | None = None) -> bytes:
    """The PDF bytes of a figshare article (DOI or URL). Raises Unreachable (one line why) when it can't be fetched."""
    http, wait = http or _default_http, wait or _default_wait
    aid = article_id(ident)
    if not aid:
        raise Unreachable("not a figshare DOI")
    r = _get(API + aid, http, wait)
    if r.status != 200:
        raise Unreachable(f"api.figshare.com: HTTP {r.status} for article {aid}")
    try:
        art = json.loads(r.body.decode("utf-8"))
    except ValueError as e:
        raise Unreachable("api.figshare.com answered no JSON") from e
    url = pick_pdf(art if isinstance(art, dict) else {})
    if not url:
        raise Unreachable("no open pdf file in this figshare article")
    for _ in range(4):
        r = _get(url, http, wait)
        loc = r.headers.get("location")
        if r.status in (301, 302, 303, 307, 308) and loc:
            url = urllib.parse.urljoin(url, loc)
            continue
        if r.status == 200 and r.body[:5] == b"%PDF-":
            return r.body
        raise Unreachable(f"download answered HTTP {r.status} without a PDF")
    raise Unreachable("too many redirects")
