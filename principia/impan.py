"""IMPAN open-copy resolver (DOI prefix 10.4064: Acta Arithmetica, Colloquium Mathematicum, Studia, Fundamenta).

IMPAN's article pages offer a free PDF under CC BY, though OpenAlex doesn't mark them open (backlog #601). The route:

1. DOI -> product id. The volume page on www.impan.pl lists every article with its "DOI: ..." and a
   `shop/.../transaction/download/product/<id>` link (ids are not derivable from the DOI). When the DOI doesn't name
   its volume, or the volume page lacks it, the doi.org redirect is followed by hand instead.
2. GET the download link with redirects off: volumes >= 109 answer with the PDF; older ones answer 302 to
   http://matwbn.icm.edu.pl/ksiazki/.../<item>.pdf, where <item> is a running number that only the Location header
   tells. matwbn's robots.txt allows crawlers with Crawl-delay 10, so that host is paced at 12 s.

Never EuDML (it disallows ClaudeBot). Generic User-Agent, no email. A 401/403/429 or a bot check is "unreachable":
we never route around it. Pacing goes through principia/pacer.py, so it holds across processes.
"""

from __future__ import annotations

import re
import time
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Callable
from typing import Any, NamedTuple

from principia import pacer
from principia.litkit import net

PREFIX = "10.4064/"
UA = "research-reader"
GAPS: dict[str, float] = {
    "www.impan.pl": 3.0,
    "journals.impan.pl": 3.0,
    "doi.org": 1.0,
    "matwbn.icm.edu.pl": 12.0,
}
JOURNALS = {
    "aa": "acta-arithmetica",
    "cm": "colloquium-mathematicum",
    "sm": "studia-mathematica",
    "fm": "fundamenta-mathematicae",
}
BASE = "https://www.impan.pl"
ALLOWED_HOSTS = (
    "www.impan.pl",
    "journals.impan.pl",
    "impan.pl",
    "matwbn.icm.edu.pl",
    "doi.org",
)
MAX_PDF = 80 * 1024 * 1024


class Reply(NamedTuple):
    status: int
    headers: dict[str, str]
    body: bytes


Http = Callable[[str], Reply]
Wait = Callable[[str, float], None]


class Unreachable(Exception):
    """The source can't or won't answer (403, bot check, 5xx, no route); message is one user-facing line."""


def is_impan(doi: str | None) -> bool:
    return (
        (doi or "").strip().lower().removeprefix("https://doi.org/").startswith(PREFIX)
    )


def _suffix(doi: str) -> str:
    return doi.strip().lower().removeprefix("https://doi.org/")[len(PREFIX) :]


def journal_volume(doi: str) -> tuple[str, int] | None:
    """('acta-arithmetica', 137) from 10.4064/aa137-3-4 or 10.4064/aa-30-3-241-252; None when the suffix has no volume
    (e.g. aa8385-9-2016, a manuscript number)."""
    m = re.match(r"(aa|cm|sm|fm)-?(\d{1,3})-\d+", _suffix(doi))
    return (JOURNALS[m.group(1)], int(m.group(2))) if m else None


def _default_http(url: str) -> Reply:
    """One GET, redirects not followed (the Location header is the point). HTTP errors are returned, not raised."""

    class NoRedirect(urllib.request.HTTPRedirectHandler):
        handler_order = 100  # before the default redirect handler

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
    """Paced GET of one allowed host; 401/403/429 and 5xx become Unreachable (never retried around)."""
    host = urllib.parse.urlsplit(url).netloc.lower()
    if host not in ALLOWED_HOSTS:
        raise Unreachable(f"refusing to follow a redirect to {host}")
    wait(host, GAPS.get(host, 3.0))
    r = http(url)
    if r.status in (401, 403, 429):
        raise Unreachable(
            f"{host}: HTTP {r.status} (blocked or bot check; not worked around)"
        )
    if r.status >= 500:
        raise Unreachable(f"{host}: HTTP {r.status}")
    return r


def _text(r: Reply) -> str:
    return r.body.decode("utf-8", "replace")


def product_from_volume(doi: str, html: str) -> str | None:
    """The download product id of `doi` on a volume page: each <li> has "DOI: <doi>" and its download link."""
    want = doi.strip().lower().removeprefix("https://doi.org/")
    for li in re.split(r"<li\b", html):
        m = re.search(r"DOI:\s*(10\.4064/[^\s<]+)", li)
        if m and m.group(1).lower() == want:
            p = re.search(r"transaction/download/product/(\d+)", li)
            return p.group(1) if p else None
    return None


def _product_via_doi(doi: str, http: Http, wait: Wait) -> str | None:
    """Follow doi.org to the article page by hand (at most 6 hops) and read the product id off it."""
    url = "https://doi.org/" + doi.strip().lower().removeprefix("https://doi.org/")
    for _ in range(6):
        r = _get(url, http, wait)
        loc = r.headers.get("location")
        if r.status in (301, 302, 303, 307, 308) and loc:
            url = urllib.parse.urljoin(url, loc)
            continue
        m = re.search(r"transaction/download/product/(\d+)", _text(r))
        return m.group(1) if m else None
    return None


def find_product(doi: str, http: Http, wait: Wait) -> str:
    jv = journal_volume(doi)
    if jv:
        j, vol = jv
        page = _get(
            f"{BASE}/en/publishing-house/journals-and-series/{j}/all/{vol}", http, wait
        )
        if page.status == 200:
            pid = product_from_volume(doi, _text(page))
            if pid:
                return pid
    pid = _product_via_doi(doi, http, wait)
    if not pid:
        raise Unreachable("no IMPAN download link found for this DOI")
    return pid


def fetch_pdf(doi: str, http: Http | None = None, wait: Wait | None = None) -> bytes:
    """The PDF bytes of an IMPAN DOI. Raises Unreachable (with one line why) when it can't be fetched politely."""
    http, wait = http or _default_http, wait or _default_wait
    if not is_impan(doi):
        raise Unreachable("not an IMPAN DOI")
    url = f"{BASE}/shop/en/publication/transaction/download/product/{find_product(doi, http, wait)}"
    for _ in range(3):
        r = _get(url, http, wait)
        loc = r.headers.get("location")
        if r.status in (301, 302, 303, 307, 308) and loc:
            url = urllib.parse.urljoin(url, loc)
            continue
        if r.status == 200 and r.body[:5] == b"%PDF-":
            return r.body
        raise Unreachable(f"download answered HTTP {r.status} without a PDF")
    raise Unreachable("too many redirects")
