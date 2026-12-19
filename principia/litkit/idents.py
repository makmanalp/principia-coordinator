"""Identifier registry: one place that knows every id scheme we understand (work/lit-design/RECORDS.md).

Per scheme: a regex that finds it in raw text, a normalizer (prefixes, URL forms, case -> one canonical form) and a URL
template. Used by the unified index (principia/unified.py) for ids, dedupe and `./p lit local doi:10....` lookups.

  normalize(scheme, value) -> canonical str or None     url(scheme, value) -> str or None
  find_all(text) -> {scheme: [canonical, ...]}           parse(query) -> (scheme, canonical) or None (one id typed alone)
  ids_of(record_like) -> {scheme: [...]}                 exportable(ids) -> ids without local-only schemes (email)
  STRONG: schemes whose match means "same work" (doi, arxiv, zenodo, openalex W, isbn)

Quirks: arXiv versions are split off (canonical id has none; `arxiv_version` keeps it). The arXiv DOI 10.48550/arXiv.X
and the Zenodo DOI 10.5281/zenodo.N also yield the arxiv / zenodo id. Bare arXiv ids, Stacks tags and Lean names are
only recognised by parse() (a query that is just the id) or with a prefix/URL in running text: bare numbers like
1234.5678 are too common in prose. Emails are local_only: never exported, used only to merge people locally.
"""
import re
from collections.abc import Callable, Collection
from typing import Any
import urllib.parse

from principia.litkit import snapshot_db

_TRAIL = ".,;:)]}>'\"”’"


def _strip_trail(s: str) -> str:
    s = s.strip()
    while s and s[-1] in _TRAIL:
        if s[-1] == ")" and s.count("(") >= s.count(")"):  # balanced: 10.1016/0022-314x(76)90012-2 keeps its ')'
            break
        s = s[:-1]
    return s


# ---------------------------------------------------------------------- normalizers
def norm_doi(v: str) -> str | None:
    v = urllib.parse.unquote(v.strip())
    v = re.sub(r"^(?:https?://)?(?:dx\.)?doi\.org/|^doi:\s*|^https?://(?:www\.)?doi\.org/", "", v, flags=re.I)
    v = _strip_trail(v)
    m = re.match(r"10\.\d{4,9}/\S+$", v)
    return v.lower() if m else None


_AX_NEW = r"\d{4}\.\d{4,5}"
_AX_OLD = r"[a-z][a-z\-]*(?:\.[A-Za-z]{2})?/\d{7}"
_AX = re.compile(rf"^({_AX_NEW}|{_AX_OLD})(v\d+)?$", re.I)


def arxiv_split(v: str) -> tuple[str, str] | None:
    """-> (canonical id, version or '') or None."""
    v = v.strip()
    v = re.sub(r"^(?:https?://)?(?:www\.|export\.)?arxiv\.org/(?:abs|pdf|html)/", "", v, flags=re.I)
    v = re.sub(r"^arxiv:\s*", "", v, flags=re.I)
    m = re.match(r"^10\.48550/arxiv\.(.+)$", v, re.I)
    if m:
        v = m.group(1)
    v = _strip_trail(re.sub(r"\.pdf$", "", v, flags=re.I))
    m = _AX.match(v)
    if not m:
        return None
    ident = m.group(1)
    if "/" in ident:
        a, b = ident.split("/")
        ident = a.lower() + "/" + b
    return ident, (m.group(2) or "").lower()


def norm_arxiv(v: str) -> str | None:
    r = arxiv_split(v)
    return r[0] if r else None


def arxiv_version(v: str) -> str:
    r = arxiv_split(v)
    return r[1] if r else ""


def norm_zenodo(v: str) -> str | None:
    m = re.search(r"(?:zenodo\.org/(?:records?|deposit|doi/10\.5281/zenodo\.)/?|10\.5281/zenodo\.|^zenodo:\s*|^)(\d{4,9})\b",
                  v.strip(), re.I)
    return m.group(1) if m else None


def norm_openalex(v: str) -> str | None:
    m = re.search(r"(?:openalex\.org/(?:works/|authors/)?|^openalex:\s*|^oa:\s*|^)([WAwa]\d{4,12})$", _strip_trail(v.strip()))
    return m.group(1).upper() if m else None


def norm_s2(v: str) -> str | None:
    v = _strip_trail(v.strip())
    m = re.search(r"corpusid:\s*(\d+)", v, re.I)
    if m:
        return "CorpusId:" + m.group(1)
    m = re.search(r"(?:semanticscholar\.org/paper/(?:[^/]+/)?|^s2:\s*|^)([0-9a-f]{40})$", v, re.I)
    return m.group(1).lower() if m else None


def norm_zbmath(v: str) -> str | None:
    m = re.search(r"(?:zbl\.?\s*|an:\s*|^zbmath:\s*|^)(\d{3,4}\.\d{5})\b", v.strip(), re.I)
    return m.group(1) if m else None


def norm_mr(v: str) -> str | None:
    m = re.search(r"(?:\bmr\s*|mr=|^mr:\s*|^)(\d{5,8})\b", v.strip(), re.I)
    return m.group(1).lstrip("0") or None if m else None


def norm_hal(v: str) -> str | None:
    m = re.search(r"\b((?:hal|tel|inria|cea|halshs|insu)-\d{8})(?:v\d+)?\b", v.strip(), re.I)
    return m.group(1).lower() if m else None


def _isbn10_ok(d: str) -> bool:
    s = sum((10 - i) * (10 if c in "Xx" else int(c)) for i, c in enumerate(d))
    return s % 11 == 0


def _isbn13_ok(d: str) -> bool:
    return sum((1 if i % 2 == 0 else 3) * int(c) for i, c in enumerate(d)) % 10 == 0


def norm_isbn(v: str) -> str | None:
    """Canonical ISBN-13 (digits only); ISBN-10 is converted. Checksums validated."""
    d = re.sub(r"[\s\-]", "", re.sub(r"^isbn(?:-1[03])?:?\s*", "", v.strip(), flags=re.I)).upper()
    if re.fullmatch(r"\d{9}[\dX]", d) and _isbn10_ok(d):
        b = "978" + d[:9]
        c = (10 - sum((1 if i % 2 == 0 else 3) * int(x) for i, x in enumerate(b)) % 10) % 10
        return b + str(c)
    if re.fullmatch(r"97[89]\d{10}", d) and _isbn13_ok(d):
        return d
    return None


def orcid_ok(v: str) -> bool:
    d = v.replace("-", "")
    if not re.fullmatch(r"\d{15}[\dX]", d):
        return False
    t = 0
    for c in d[:15]:
        t = (t + int(c)) * 2
    r = (12 - t % 11) % 11
    return d[15] == ("X" if r == 10 else str(r))


def norm_orcid(v: str) -> str | None:
    m = re.search(r"(\d{4})-?(\d{4})-?(\d{4})-?(\d{3}[\dXx])", v.strip())
    if not m:
        return None
    o = "-".join(m.groups()).upper()
    return o if orcid_ok(o) else None


def norm_oeis(v: str) -> str | None:
    m = re.search(r"(?:oeis\.org/|^oeis:\s*|^)(A\d{6})\b", v.strip(), re.I)
    return m.group(1).upper() if m else None


def norm_stacks(v: str) -> str | None:
    m = re.search(r"(?:stacks\.math\.columbia\.edu/tag/|^stacks:\s*|^tag\s+|^)([0-9A-Za-z]{4})$", _strip_trail(v.strip()), re.I)
    if not m:
        return None
    t = m.group(1).upper()
    return t if re.search(r"\d", t) else None  # real tags all carry a digit; this keeps words like "LEAN" out


_LEAN_NAME = re.compile(r"^[A-Za-z_À-ɏͰ-Ͽ][\w'!?₀-ₜÀ-ɏͰ-Ͽ]*"
                        r"(?:\.[A-Za-z_À-ɏͰ-Ͽ\d][\w'!?₀-ₜÀ-ɏͰ-Ͽ]*)*$")


def norm_lean(v: str) -> str | None:
    v = _strip_trail(v.strip().strip("`"))
    v = re.sub(r"^lean:\s*", "", v, flags=re.I)
    v = re.sub(r"^_root_\.", "", v)
    return v if v and _LEAN_NAME.match(v) else None


def norm_github(v: str) -> str | None:
    m = re.search(r"(?:github\.com[/:]|^github:\s*|^gh:\s*)([A-Za-z0-9][\w.\-]*)/([\w.\-]+?)(?:\.git)?(?:[/#?].*)?$",
                  _strip_trail(v.strip()), re.I)
    return f"{m.group(1)}/{m.group(2)}".lower() if m else None


def norm_principia(v: str) -> str | None:
    m = re.search(r"\b(n-[0-9a-f]{10}|(?:m|lean|think)-[0-9a-f]{12})\b", v.strip())
    return m.group(1) if m else None


_TRACK = re.compile(r"^(utm_\w+|fbclid|gclid|mc_eid|mc_cid|ref|ref_src)$", re.I)


def norm_url(v: str) -> str | None:
    v = _strip_trail(v.strip())
    try:
        p = urllib.parse.urlsplit(v)
    except ValueError:
        return None
    if p.scheme.lower() not in ("http", "https") or not p.netloc:
        return None
    host = p.netloc.lower()
    host = host[4:] if host.startswith("www.") else host
    host = re.sub(r":(80|443)$", "", host)
    q = urllib.parse.urlencode([(k, x) for k, x in urllib.parse.parse_qsl(p.query, keep_blank_values=True)
                                if not _TRACK.match(k)])
    path = p.path.rstrip("/") or ""
    return f"https://{host}{path}" + (f"?{q}" if q else "")


def norm_email(v: str) -> str | None:
    v = _strip_trail(v.strip())
    v = re.sub(r"^mailto:", "", v, flags=re.I)
    return v.lower() if re.fullmatch(r"[\w.+\-]+@[\w\-]+(?:\.[\w\-]+)+", v) else None


# ---------------------------------------------------------------------- the registry
class Scheme:
    def __init__(self, name: str, find: re.Pattern[str], norm: Callable[[str], str | None], url: str | None = None,
                 strong: bool = False, local_only: bool = False) -> None:
        self.name, self.find, self.norm, self.url, self.strong, self.local_only = name, find, norm, url, strong, local_only


def _r(p: str, f: int = re.I) -> re.Pattern[str]:
    return re.compile(p, f)


SCHEMES = {s.name: s for s in [
    Scheme("doi", _r(r"(?:doi\.org/|doi:\s*)?\b10\.\d{4,9}/[^\s\"<>{}|\\^`\[\]]+"), norm_doi, "https://doi.org/{}", True),
    Scheme("arxiv", _r(rf"(?:arxiv\.org/(?:abs|pdf|html)/|arxiv:\s*)(?:{_AX_NEW}|{_AX_OLD})(?:v\d+)?|10\.48550/arxiv\.\S+"),
           norm_arxiv, "https://arxiv.org/abs/{}", True),
    Scheme("zenodo", _r(r"zenodo\.org/(?:records?|deposit)/\d+|10\.5281/zenodo\.\d+"), norm_zenodo,
           "https://zenodo.org/records/{}", True),
    Scheme("openalex", _r(r"openalex\.org/(?:works/|authors/)?[WA]\d{4,12}\b|\bopenalex:\s*[WA]\d+"), norm_openalex,
           "https://openalex.org/{}", True),  # strong only for works (W...): see strong_ids()
    Scheme("s2", _r(r"semanticscholar\.org/paper/(?:[^/\s]+/)?[0-9a-f]{40}|corpusid:\s*\d+"), norm_s2,
           "https://www.semanticscholar.org/paper/{}"),
    Scheme("zbmath", _r(r"\bzbl\.?\s*\d{3,4}\.\d{5}\b|zbmath\.org/\?q=an:\d{3,4}\.\d{5}"), norm_zbmath,
           "https://zbmath.org/?q=an:{}"),
    Scheme("mr", _r(r"\bMR\s?\d{5,8}\b|mathscinet[^\s]*mr=\d+", 0), norm_mr, "https://mathscinet.ams.org/mathscinet-getitem?mr=MR{}"),
    Scheme("hal", _r(r"\b(?:hal|tel|inria|halshs)-\d{8}(?:v\d+)?\b"), norm_hal, "https://hal.science/{}"),
    Scheme("isbn", _r(r"\bISBN(?:-1[03])?:?\s*(?:97[89][\s\-]?)?(?:\d[\s\-]?){9}[\dX]\b"), norm_isbn, None, True),
    Scheme("orcid", _r(r"\b\d{4}-\d{4}-\d{4}-\d{3}[\dX]\b"), norm_orcid, "https://orcid.org/{}"),
    Scheme("oeis", _r(r"\bA\d{6}\b", 0), norm_oeis, "https://oeis.org/{}"),
    Scheme("stacks", _r(r"stacks\.math\.columbia\.edu/tag/[0-9A-Za-z]{4}|\bstacks:\s*[0-9A-Z]{4}\b|\bTag\s+[0-9A-Z]{4}\b"),
           norm_stacks, "https://stacks.math.columbia.edu/tag/{}"),
    Scheme("lean", _r(r"\blean:\s*[\w.'!?]+"), norm_lean, None),
    Scheme("github", _r(r"github\.com/[A-Za-z0-9][\w.\-]*/[\w.\-]+"), norm_github, "https://github.com/{}"),
    Scheme("principia", _r(r"\b(?:n-[0-9a-f]{10}|(?:m|lean|think)-[0-9a-f]{12})\b", 0), norm_principia, None),
    Scheme("email", _r(r"[\w.+\-]+@[\w\-]+(?:\.[\w\-]+)+"), norm_email, None, local_only=True),
    Scheme("url", _r(r"https?://[^\s\"<>{}|\\^`\[\]]+"), norm_url, "{}"),
]}
STRONG = tuple(n for n, s in SCHEMES.items() if s.strong)


def normalize(scheme: str, value: object) -> str | None:
    s = SCHEMES.get(scheme)
    if s is None or value is None:
        return None
    try:
        return s.norm(str(value))
    except (ValueError, TypeError):
        return None


def url(scheme: str, value: object) -> str | None:
    s = SCHEMES.get(scheme)
    v = normalize(scheme, value)
    return s.url.format(v) if s and s.url and v else None


def add(ids: dict[str, list[str]], scheme: str, value: object) -> dict[str, list[str]]:
    """Normalize and add value to ids {scheme: [..]} (no duplicates). Also derives arxiv/zenodo ids from their DOIs."""
    v = normalize(scheme, value)
    if not v:
        return ids
    lst = ids.setdefault(scheme, [])
    if v not in lst:
        lst.append(v)
    if scheme == "doi":
        if v.startswith("10.48550/arxiv."):
            add(ids, "arxiv", v)
        elif v.startswith("10.5281/zenodo."):
            add(ids, "zenodo", v)
    elif scheme == "zenodo":
        d = f"10.5281/zenodo.{v}"
        if d not in ids.get("doi", []):
            ids.setdefault("doi", []).append(d)
    return ids


def find_all(text: str | None, schemes: Collection[str] | None = None, url_fallback: bool = False) -> dict[str, list[str]]:
    """{scheme: [canonical, ...]} for every id found in raw text. URLs are kept only when url_fallback (or asked for)
    and no other scheme claimed them."""
    ids = {}
    text = text or ""
    claimed = []
    for name, s in SCHEMES.items():
        if name == "url" or (schemes and name not in schemes):
            continue
        for m in s.find.finditer(text):
            if add(ids, name, m.group(0)).get(name):
                claimed.append(m.span())
    if url_fallback or (schemes and "url" in schemes):
        for m in SCHEMES["url"].find.finditer(text):
            if not any(a <= m.start() < b or m.start() <= a < m.end() for a, b in claimed):
                add(ids, "url", m.group(0))
    return ids


def merge(*idss: dict[str, Any] | None) -> dict[str, list[str]]:
    out = {}
    for ids in idss:
        for k, vs in (ids or {}).items():
            for v in vs if isinstance(vs, (list, tuple)) else [vs]:
                add(out, k, v)
    return out


def strong_ids(ids: dict[str, Any] | None) -> list[tuple[str, str]]:
    """[(scheme, value)] that identify the same work across sources (openalex: works only). One implementation, shared with
    the standalone snapshot builder (litkit/snapshot_db.py; its STRONG tuple must equal STRONG here: tests/test_snapshot_db.py)."""
    return snapshot_db.strong_ids(ids)


def exportable(ids: dict[str, Any] | None) -> dict[str, Any]:
    return {k: v for k, v in (ids or {}).items() if not SCHEMES.get(k) or not SCHEMES[k].local_only}


_PREFIXED = re.compile(r"^([a-z0-9]+):\s*(\S.*)$", re.I)
_PREFIX_ALIAS = {"oa": "openalex", "gh": "github", "zbl": "zbmath", "tag": "stacks", "n": "principia"}


def parse(q: str | None) -> tuple[str, str] | None:
    """One id typed alone (`doi:10.1/x`, `arXiv:2101.00001v2`, `0000-0002-1825-0097`, `stacks:01ZM`, a DOI URL...)
    -> (scheme, canonical) or None. Bare words are tried in a fixed order; bare Lean names are not ids here (a
    CamelCase word is also an ordinary query): use `lean:Name`."""
    q = (q or "").strip()
    if not q or " " in q.strip() and not q.lower().startswith(("isbn", "zbl", "mr ")):
        return None
    m = _PREFIXED.match(q)
    if m and not q.lower().startswith(("http:", "https:", "10.")):
        sch = _PREFIX_ALIAS.get(m.group(1).lower(), m.group(1).lower())
        if sch in SCHEMES:
            v = normalize(sch, q if sch in ("arxiv", "isbn", "s2", "doi", "lean", "github") else m.group(2))
            if sch == "principia":
                v = normalize(sch, q)
            return (sch, v) if v else None
    if q.lower().startswith(("http://", "https://")):
        for sch in ("doi", "arxiv", "zenodo", "openalex", "s2", "orcid", "oeis", "stacks", "github", "zbmath", "hal"):
            if SCHEMES[sch].find.search(q) or (sch == "orcid" and "orcid.org" in q.lower()):
                v = normalize(sch, q)
                if v:
                    return sch, v
        v = norm_url(q)
        return ("url", v) if v else None
    for sch in ("doi", "arxiv", "orcid", "principia", "oeis", "isbn", "zbmath", "hal", "stacks"):
        if sch == "zbmath" and not q.lower().startswith("zbl"):
            continue
        v = normalize(sch, q)
        if v and (sch != "stacks" or re.fullmatch(r"0[0-9A-Z]{3}", q)):  # every Stacks tag starts with 0 (not a year)
            return sch, v
    if re.fullmatch(r"MR\s?\d{5,8}", q):
        v = norm_mr(q)
        return ("mr", v) if v else None
    return None
