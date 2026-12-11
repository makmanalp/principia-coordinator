"""lit: literature / math search over public APIs, cached, one line per hit.

usage: principia lit <source> <query> [--n N] [--json] [--refresh] [options]
       principia lit all <query>          fan-out over the literature sources, merged, deduped by DOI/arXiv id
       principia lit local <query>        our own corpus only (no network): work/library summaries and paper
                                          texts, work/ memos and fetched Lean, log/notes_cache (Principia notes)
       principia lit cache <query>        earlier API results in log/lit_cache matching the query's words
       principia lit sources              list sources and whether each is ready (keys present?)
`all` is local-first: LOCAL and CACHE hits (up to 5 each) come first, then the remote sources;
--local-only skips the remote sources.

Keyless sources:
  arxiv       arXiv API (Atom; >=3 s between calls). Field prefixes work: ti: au: abs: cat:
  zbmath      zbMATH Open (classic literature). --msc 11B83 (Collatz/3x+1), --years 1970-1990;
              zbMATH syntax works in the query: au: ti: py: cc: & | ! "phrase"
  mo, mse     MathOverflow / Math.SE (Stack Exchange excerpts; honours `backoff`)
  oeis        OEIS search (sequences, or words). Often behind a Cloudflare challenge: then says so
  crossref    Crossref works (DOI metadata). Polite pool if [lit] crossref_mailto is set
  loogle      Loogle: Lean/Mathlib search by name and type pattern (e.g. "Nat.Prime, Nat.factorial")
  leansearch  LeanSearch: natural-language Mathlib search
Key-ready sources (principia.toml [lit] or env; otherwise one "no key configured" line):
  s2          Semantic Scholar search          (s2_key / S2_API_KEY). --recs <paperId|arXiv:..|DOI:..>
              papers like this; --cites <id> citing papers; --snippets full-text snippet search
  openalex    OpenAlex works search            (openalex_key / OPENALEX_API_KEY). --cites <W-id> citing works
  exa         Exa search, category research paper (exa_key / EXA_API_KEY)
  --anon      s2/openalex without a key (shared anonymous pool; s2 often answers 429)

Options: --n N (default 8)  --json (machine output)  --refresh (skip the cache)
`all` uses arxiv, zbmath, mo, crossref (+ s2, openalex, exa when keys are configured); --sources a,b,c overrides.
Cache: log/lit_cache/ (7 days). Keys are sent only in headers, never printed, logged or cached.
"""
import argparse
import concurrent.futures
import gzip
import hashlib
import html
import json
import os
import re
import socket
import sys
import time
import tomllib
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

from principia import paths

CACHE = paths.LOG / "lit_cache"
TTL = 7 * 86400
UA = "principia-lit/0.1 (research literature search)"
PACE = {"arxiv": 3.1, "oeis": 1.0, "leansearch": 10.0, "s2": 1.1, "se": 0.5}  # min seconds between calls per host
KEYS = {"s2": ("s2_key", ["S2_API_KEY", "SEMANTIC_SCHOLAR_API_KEY"]),
        "openalex": ("openalex_key", ["OPENALEX_API_KEY"]),
        "exa": ("exa_key", ["EXA_API_KEY"])}
ALL_DEFAULT = ["arxiv", "zbmath", "mo", "crossref"]
ALL_KEYED = ["s2", "openalex", "exa"]
SLEEP = time.sleep  # tests patch this


class Unavailable(Exception):
    """A source can't answer right now (no key, blocked, quota). Message is one user-facing line."""


# ---------------------------------------------------------------- config (keys never leave this module)

def _conf():
    path = os.environ.get("PRINCIPIA_CONFIG") or str(paths.ROOT / "principia.toml")
    try:
        with open(path, "rb") as f:
            return tomllib.load(f).get("lit", {}) or {}
    except (OSError, tomllib.TOMLDecodeError):
        return {}


SECRETS_ENV = os.path.expanduser("~/.config/principia/secrets.env")


def _secrets_env():
    """KEY=value pairs from ~/.config/principia/secrets.env (`export ` prefix and quotes allowed).
    Lets processes that started before the user's shell profile sourced it still find the keys."""
    out = {}
    path = os.environ.get("PRINCIPIA_SECRETS_ENV") or SECRETS_ENV
    try:
        with open(path) as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, v = line.removeprefix("export ").split("=", 1)
                out[k.strip()] = v.strip().strip('"').strip("'")
    except OSError:
        pass
    return out


def key_for(source):
    name, envs = KEYS[source]
    for e in envs:
        if os.environ.get(e):
            return os.environ[e]
    sec = _secrets_env()
    for e in envs:
        if sec.get(e):
            return sec[e]
    return _conf().get(name) or None


# ---------------------------------------------------------------- HTTP: pacing, backoff, cache

_OPENER = urllib.request.build_opener()


def _urlopen(req, timeout):
    """Single network entry point (tests replace it). Returns (status, headers, body bytes)."""
    with _OPENER.open(req, timeout=timeout) as r:
        raw = r.read()
        if r.headers.get("Content-Encoding") == "gzip":
            raw = gzip.decompress(raw)
        return r.status, r.headers, raw


def _pace(host_key):
    """Keep >= PACE[host_key] seconds between calls, across processes (timestamp file in the cache dir)."""
    gap = PACE.get(host_key)
    if not gap:
        return
    CACHE.mkdir(parents=True, exist_ok=True)
    f = CACHE / f"_pace_{host_key}"
    try:
        last = float(f.read_text())
    except (OSError, ValueError):
        last = 0.0
    wait = last + gap - time.time()
    if wait > 0:
        SLEEP(min(wait, gap))
    f.write_text(str(time.time()))


def fetch(url, *, data=None, headers=None, pace=None, timeout=40, tries=4):
    """GET (or POST JSON when data is given) -> body bytes. Exponential backoff on 429/503/network errors.
    Error messages never include headers (where keys live)."""
    h = {"User-Agent": UA, "Accept": "application/json", "Accept-Encoding": "gzip"}
    h.update(headers or {})
    body = None
    if data is not None:
        body = json.dumps(data).encode()
        h["Content-Type"] = "application/json"
    delay = 2.0
    for attempt in range(tries):
        if pace:
            _pace(pace)
        req = urllib.request.Request(url, data=body, headers=h, method="POST" if body is not None else "GET")
        try:
            return _urlopen(req, timeout)[2]
        except urllib.error.HTTPError as e:
            if e.code in (429, 503) and attempt < tries - 1:
                ra = (e.headers or {}).get("Retry-After") if e.headers else None
                wait = float(ra) if ra and str(ra).isdigit() and float(ra) <= 60 else delay
                SLEEP(wait)
                delay *= 2
                continue
            raise
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError):
            if attempt < tries - 1:
                SLEEP(delay)
                delay *= 2
                continue
            raise


def fetch_json(url, **kw):
    return json.loads(fetch(url, **kw).decode("utf-8"))


def _cache_path(source, query, params):
    k = json.dumps([source, query, sorted(params.items())], sort_keys=True, default=str)
    return CACHE / (hashlib.sha1(k.encode()).hexdigest()[:20] + ".json")


def cached(source, query, params, fn, refresh=False):
    """Hits for (source, query, params) from the cache if younger than TTL, else fn() (stored on success)."""
    p = _cache_path(source, query, params)
    if not refresh and p.exists():
        try:
            d = json.loads(p.read_text())
            if time.time() - d["t"] < TTL:
                return d["hits"]
        except (OSError, ValueError, KeyError):
            pass
    hits = fn()
    CACHE.mkdir(parents=True, exist_ok=True)
    tmp = str(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump({"t": time.time(), "source": source, "query": query, "hits": hits}, f)
    os.replace(tmp, p)
    return hits


# ---------------------------------------------------------------- helpers

def _clean(s, n=None):
    s = html.unescape(re.sub(r"<[^>]+>", "", s or ""))
    s = re.sub(r"\s+", " ", s).strip()
    return s[:n] if n else s


def _q(params):
    return urllib.parse.urlencode(params, quote_via=urllib.parse.quote)


def hit(source, title, *, year=None, authors=(), id=None, url=None, doi=None, arxiv=None, snippet=""):
    if doi:
        doi = re.sub(r"^https?://(dx\.)?doi\.org/", "", doi).lower()
    if arxiv:
        arxiv = re.sub(r"v\d+$", "", re.sub(r"^(https?://arxiv\.org/abs/|arXiv:)", "", arxiv, flags=re.I))
    return {"source": source, "year": int(year) if year and str(year)[:4].isdigit() else None,
            "authors": [a for a in authors if a][:6], "title": _clean(title),
            "id": id or (f"arXiv:{arxiv}" if arxiv else (f"doi:{doi}" if doi else url)),
            "url": url, "doi": doi, "arxiv": arxiv, "snippet": _clean(snippet, 300)}


def _arxiv_from_doi(doi):
    m = re.match(r"10\.48550/arxiv\.(.+)", doi or "", re.I)
    return m.group(1) if m else None


# ---------------------------------------------------------------- adapters: (query, n, opts) -> [hit]

ATOM = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}


STRUCTURED = re.compile(r"\b(ti|au|abs|cat|all|co|jr|id|py|cc|an|so|ut):|[&|!()]")


def words_of(q):
    """Query words without stopwords and AND/OR; "quoted phrases" kept whole."""
    return [w for w in re.findall(r'"[^"]+"|\S+', q) if w.upper() not in ("AND", "OR") and w.lower() not in STOP]


def anchor_of(ws):
    """The first name-like word (capitalised, or containing a digit: Collatz, Krasikov, 3x+1), if any."""
    return next((w for w in ws if w[:1].isupper() or re.search(r"\d", w)), None)


def _arxiv_query(q, relaxed=False):
    """AND of all words; relaxed: anchor AND (other words OR'ed), or a plain OR without an anchor."""
    if STRUCTURED.search(q):
        return q
    ws = words_of(q)
    if not relaxed:
        return " AND ".join(f"all:{w}" for w in ws)
    a = anchor_of(ws)
    rest = " OR ".join(f"all:{w}" for w in ws if w != a)
    return f"all:{a} AND ({rest})" if a and rest else rest or f"all:{a}"


def src_arxiv(q, n, o):
    """All words must match (AND); if nothing does and there are >= 3 words, retry once relaxed: the first
    name-like word AND any of the others (arXiv ranks by relevance, so more matching words come first)."""
    def run(sq):
        url = "https://export.arxiv.org/api/query?" + _q({"search_query": sq, "start": 0, "max_results": n,
                                                           "sortBy": "relevance"})
        return ET.fromstring(fetch(url, pace="arxiv", headers={"Accept": "application/atom+xml"})).findall(
            "a:entry", ATOM)
    entries = run(_arxiv_query(q))
    if not entries and not STRUCTURED.search(q) and len(words_of(q)) >= 3:
        entries = run(_arxiv_query(q, relaxed=True))
    out = []
    for e in entries:
        aid = (e.findtext("a:id", "", ATOM) or "").rsplit("/abs/", 1)[-1]
        out.append(hit("arxiv", e.findtext("a:title", "", ATOM), year=(e.findtext("a:published", "", ATOM))[:4],
                       authors=[a.findtext("a:name", "", ATOM) for a in e.findall("a:author", ATOM)],
                       arxiv=aid, doi=e.findtext("arxiv:doi", None, ATOM), url=f"https://arxiv.org/abs/{aid}",
                       snippet=e.findtext("a:summary", "", ATOM)))
    return out


ZB_HIDDEN = "contents unavailable"


def _zb(x):
    return None if not x or ZB_HIDDEN in str(x) else x


def _zb_search(s, n):
    try:
        return fetch_json("https://api.zbmath.org/v1/document/_search?" + _q(
            {"search_string": s, "page": 0, "results_per_page": n})).get("result") or []
    except urllib.error.HTTPError as e:
        if e.code == 404:  # zbMATH answers 404 for "no documents found"
            return []
        raise


def src_zbmath(q, n, o):
    """All words must match; if nothing does and there are >= 3 words, retry once with anchor & (w2 | w3 ...)."""
    filt = (f" & cc:{o['msc']}" if o.get("msc") else "") + (f" & py:{o['years']}" if o.get("years") else "")
    ws = words_of(q)
    base = q if STRUCTURED.search(q) else " ".join(ws)
    res = _zb_search(base + filt, n)
    if not res and not STRUCTURED.search(q) and len(ws) >= 3:
        a = anchor_of(ws)
        rest = "(" + " | ".join(w for w in ws if w != a) + ")"
        res = _zb_search((f"{a} & {rest}" if a else rest) + filt, n)
    out = []
    for r in res:
        links = {l.get("type"): l.get("identifier") for l in r.get("links") or []}
        so = r.get("source") or {}
        src = _zb(so.get("source"))
        if not src:  # licence-withheld record: rebuild "Journal vol (year)" from the series data
            ser = (so.get("series") or [{}])[0]
            src = " ".join(str(x) for x in (ser.get("short_title") or ser.get("title"), ser.get("volume"),
                                            f"({ser.get('year')})" if ser.get("year") else None) if x)
        authors = []
        for a in (r.get("contributors") or {}).get("authors") or []:
            nm = _zb(a.get("name"))
            if not nm and a.get("codes"):  # author code like lagarias.jeffrey-c
                nm = a["codes"][0].split(".")[0].capitalize()
            authors.append(nm)
        title = _zb((r.get("title") or {}).get("title")) or "(title withheld by zbMATH licence)"
        kw = ", ".join(k for k in r.get("keywords") or [] if _zb(k))
        msc = " ".join(m.get("code", "") for m in r.get("msc") or [])
        out.append(hit("zbmath", title, year=r.get("year"), authors=authors,
                       id=f"zbl:{r.get('identifier')}", url=r.get("zbmath_url"), doi=links.get("doi"),
                       arxiv=links.get("arxiv"), snippet=f"[{msc}] {kw} | {src}" if kw else f"[{msc}] {src}"))
    return out


def _stackexchange(site, label):
    def call(q, n):
        return fetch_json("https://api.stackexchange.com/2.3/search/excerpts?" + _q(
            {"q": q, "site": site, "sort": "relevance", "order": "desc", "pagesize": n}), pace="se")

    def run(q, n, o):
        """SE search needs every word; on no hits drop the last non-name word (at most 2 retries, >= 2 kept)."""
        ws = words_of(q)
        d = call(" ".join(ws) or q, n)
        for _ in range(2):
            if d.get("items") or d.get("error_id") or len(ws) <= 2:
                break
            plain = [i for i, w in enumerate(ws) if not (w[:1].isupper() or re.search(r"\d", w))]
            ws = ws[:plain[-1]] + ws[plain[-1] + 1:] if plain else ws[:-1]
            d = call(" ".join(ws), n)
        if d.get("backoff"):  # SE asks us to wait this long before the next call to this method
            CACHE.mkdir(parents=True, exist_ok=True)
            (CACHE / "_se_backoff").write_text(str(time.time() + float(d["backoff"])))
        if d.get("error_id"):
            raise Unavailable(f"{label}: {d.get('error_name')} {d.get('error_message')}")
        base = "https://mathoverflow.net" if site == "mathoverflow" else "https://math.stackexchange.com"
        out = []
        for it in d.get("items") or []:
            qid = it.get("question_id")
            kind = it.get("item_type", "question")
            url = f"{base}/a/{it['answer_id']}" if kind == "answer" and it.get("answer_id") else f"{base}/q/{qid}"
            yr = time.gmtime(it["creation_date"]).tm_year if it.get("creation_date") else None
            out.append(hit(label, it.get("title", ""), year=yr, id=f"{label}:{qid}" + ("a" if kind == "answer" else ""),
                           url=url, snippet=f"({kind}, score {it.get('score', 0)}) {it.get('excerpt', '')}"))
        return out
    return run


def _se_backoff_check():
    try:
        until = float((CACHE / "_se_backoff").read_text())
    except (OSError, ValueError):
        return
    if until > time.time():
        SLEEP(min(until - time.time(), 60))


def src_oeis(q, n, o):
    url = "https://oeis.org/search?" + _q({"q": q, "fmt": "json", "start": 0})
    try:
        raw = fetch(url, pace="oeis", tries=2)
    except urllib.error.HTTPError as e:
        if e.code == 403:
            raise Unavailable("oeis: search is behind a Cloudflare challenge from here; use WebFetch on "
                              "https://oeis.org/search?q=... (b-files at oeis.org/Annnnnn/bnnnnnn.txt still work)")
        raise
    if raw.lstrip()[:1] == b"<":
        raise Unavailable("oeis: got an HTML page instead of JSON (Cloudflare challenge?); use WebFetch")
    d = json.loads(raw.decode("utf-8")) if raw.strip() else []
    res = d.get("results") if isinstance(d, dict) else d
    out = []
    for r in (res or [])[:n]:
        a = f"A{int(r.get('number', 0)):06d}"
        out.append(hit("oeis", r.get("name", ""), id=a, url=f"https://oeis.org/{a}",
                       authors=[_clean(r.get("author", "")).replace("_", "").split(",")[0][:40]],
                       snippet=f"{r.get('data', '')[:100]} [{r.get('keyword', '')}]"))
    return out


def src_crossref(q, n, o):
    p = {"query": q, "rows": n, "select": "DOI,title,author,issued,container-title,abstract,type"}
    mailto = _conf().get("crossref_mailto")
    if mailto:
        p["mailto"] = mailto
    d = fetch_json("https://api.crossref.org/works?" + _q(p))
    out = []
    for r in (d.get("message") or {}).get("items") or []:
        yr = (((r.get("issued") or {}).get("date-parts") or [[None]])[0] or [None])[0]
        doi = r.get("DOI")
        where = "; ".join(r.get("container-title") or []) or r.get("type", "")
        out.append(hit("crossref", " ".join(r.get("title") or [""]), year=yr,
                       authors=[a.get("family") or a.get("name") for a in r.get("author") or []],
                       doi=doi, arxiv=_arxiv_from_doi(doi), url=f"https://doi.org/{doi}",
                       snippet=f"{where} | {_clean(r.get('abstract', ''))}" if r.get("abstract") else where))
    return out


def src_loogle(q, n, o):
    d = fetch_json("https://loogle.lean-lang.org/json?" + _q({"q": q}))
    if d.get("error"):
        sug = "; suggestions: " + ", ".join(d.get("suggestions") or [])[:150] if d.get("suggestions") else ""
        raise Unavailable(f"loogle: {_clean(d['error'], 200)}{sug}")
    return [hit("loogle", h.get("name", ""), id=h.get("name"), url=h.get("module"),
                snippet=f"{_clean(h.get('type', ''))}  -- {_clean(h.get('doc') or '', 80)}".rstrip(" -"))
            for h in (d.get("hits") or [])[:n]]


def src_leansearch(q, n, o):
    d = fetch_json("https://leansearch.net/search", data={"query": [q], "num_results": n}, pace="leansearch")
    rows = d[0] if d and isinstance(d[0], list) else d
    out = []
    for r in rows[:n]:
        x = r.get("result", r)
        name = ".".join(x.get("name") or []) if isinstance(x.get("name"), list) else x.get("name", "")
        mod = ".".join(x.get("module_name") or []) if isinstance(x.get("module_name"), list) else x.get("module_name")
        out.append(hit("leansearch", name, id=name, url=mod,
                       snippet=f"{x.get('informal_name', '')}: {_clean(x.get('signature') or x.get('type') or '')}"))
    return out


S2_FIELDS = "title,year,authors,externalIds,url,tldr,abstract"


def _s2_hit(p, label="s2"):
    ext = p.get("externalIds") or {}
    tl = (p.get("tldr") or {}).get("text") if p.get("tldr") else None
    return hit(label, p.get("title") or "", year=p.get("year"), authors=[a.get("name") for a in p.get("authors") or []],
               id=f"S2:{p.get('paperId')}" if not (ext.get("ArXiv") or ext.get("DOI")) else None,
               doi=ext.get("DOI"), arxiv=ext.get("ArXiv"), url=p.get("url"), snippet=tl or p.get("abstract") or "")


def _need_key(source, o):
    k = key_for(source)
    if not k and not o.get("anon"):
        name, envs = KEYS[source]
        raise Unavailable(f"{source}: no key configured ([lit] {name} in principia.toml or ${envs[0]}; --anon to try without)")
    return k


def src_s2(q, n, o):
    k = _need_key("s2", o)
    h = {"x-api-key": k} if k else {}
    base = "https://api.semanticscholar.org"
    if o.get("recs"):
        d = fetch_json(f"{base}/recommendations/v1/papers/forpaper/{urllib.parse.quote(q, safe=':')}?" + _q(
            {"limit": n, "fields": S2_FIELDS.replace(",tldr", "")}), headers=h, pace="s2")
        return [_s2_hit(p) for p in d.get("recommendedPapers") or []][:n]
    if o.get("cites"):
        d = fetch_json(f"{base}/graph/v1/paper/{urllib.parse.quote(q, safe=':')}/citations?" + _q(
            {"limit": n, "fields": "title,year,authors,externalIds,url,abstract"}), headers=h, pace="s2")
        return [_s2_hit(r.get("citingPaper") or {}) for r in d.get("data") or []][:n]
    if o.get("snippets"):
        d = fetch_json(f"{base}/graph/v1/snippet/search?" + _q({"query": q, "limit": n}), headers=h, pace="s2")
        out = []
        for r in d.get("data") or []:
            p = r.get("paper") or {}
            ext = p.get("externalIds") or {}
            out.append(hit("s2", p.get("title") or "", authors=p.get("authors") or [],
                           id=f"S2corpus:{p.get('corpusId')}", doi=ext.get("DOI"), arxiv=ext.get("ArXiv"),
                           snippet=(r.get("snippet") or {}).get("text", "")))
        return out[:n]
    d = fetch_json(f"{base}/graph/v1/paper/search?" + _q({"query": q, "limit": n, "fields": S2_FIELDS}),
                   headers=h, pace="s2")
    return [_s2_hit(p) for p in d.get("data") or []][:n]


def src_openalex(q, n, o):
    k = _need_key("openalex", o)
    h = {"Authorization": f"Bearer {k}"} if k else {}
    p = {"per_page": n, "select": "id,doi,display_name,publication_year,authorships,ids,primary_location"}
    if o.get("cites"):
        wid = q.rsplit("/", 1)[-1]
        p["filter"] = f"cites:{wid}"
    else:
        p["search"] = q
    d = fetch_json("https://api.openalex.org/works?" + _q(p), headers=h)
    out = []
    for r in d.get("results") or []:
        ids = r.get("ids") or {}
        src = ((r.get("primary_location") or {}).get("source") or {}).get("display_name") or ""
        doi = r.get("doi") or ids.get("doi")
        out.append(hit("openalex", r.get("display_name") or "", year=r.get("publication_year"),
                       authors=[(a.get("author") or {}).get("display_name") for a in r.get("authorships") or []],
                       doi=doi, arxiv=_arxiv_from_doi(re.sub(r"^https?://doi\.org/", "", doi or "")),
                       url=r.get("id"), id=None if doi else (r.get("id") or "").rsplit("/", 1)[-1], snippet=src))
    return out


def src_exa(q, n, o):
    k = _need_key("exa", o)
    if not k:
        raise Unavailable("exa: needs a key (no anonymous API)")
    body = {"query": q, "type": _conf().get("exa_type", "auto"), "category": "research paper", "numResults": n,
            "contents": {"highlights": {"numSentences": 2, "highlightsPerUrl": 1}}}
    d = fetch_json("https://api.exa.ai/search", data=body, headers={"x-api-key": k})
    out = []
    for r in d.get("results") or []:
        url = r.get("url") or ""
        m = re.search(r"arxiv\.org/(?:abs|pdf)/([\w.\-/]+?)(?:v\d+)?(?:\.pdf)?$", url)
        out.append(hit("exa", r.get("title") or "", year=(r.get("publishedDate") or "")[:4] or None,
                       authors=[r.get("author")] if r.get("author") else [], url=url, arxiv=m.group(1) if m else None,
                       snippet=" ".join(r.get("highlights") or [])))
    return out


SOURCES = {"arxiv": src_arxiv, "zbmath": src_zbmath, "mo": _stackexchange("mathoverflow", "mo"),
           "mse": _stackexchange("math", "mse"), "oeis": src_oeis, "crossref": src_crossref, "loogle": src_loogle,
           "leansearch": src_leansearch, "s2": src_s2, "openalex": src_openalex, "exa": src_exa}
OPT_KEYS = ("msc", "years", "recs", "cites", "snippets", "anon")


def search(source, q, n=8, opts=None, refresh=False):
    o = {k: v for k, v in (opts or {}).items() if k in OPT_KEYS and v}
    fn = SOURCES[source]
    if source in KEYS:
        _need_key(source, o)  # fail before the cache so a missing key is always reported
    if source in ("mo", "mse"):
        _se_backoff_check()
    params = dict(o, n=n)
    params.pop("anon", None)
    return cached(source, q, params, lambda: fn(q, n, o), refresh=refresh)


# ---------------------------------------------------------------- merge / dedupe

def _norm_title(t):
    return re.sub(r"[^a-z0-9]", "", (t or "").lower())[:80]


def dedupe_key(h):
    if h.get("doi") and not _arxiv_from_doi(h["doi"]):
        return "doi:" + h["doi"]
    if h.get("arxiv"):
        return "arxiv:" + h["arxiv"].lower()
    if h.get("doi"):
        return "arxiv:" + _arxiv_from_doi(h["doi"]).lower()
    return "t:" + _norm_title(h.get("title")) if h.get("title") else "id:" + str(h.get("id"))


def merge(lists):
    """Round-robin over per-source lists (rank order), dedup by DOI/arXiv id (and title), joining sources.
    A DOI hit and an arXiv hit for the same paper merge when their titles match."""
    out, seen, by_title = [], {}, {}
    for i in range(max((len(l) for l in lists), default=0)):
        for l in lists:
            if i >= len(l):
                continue
            h = dict(l[i])
            k = dedupe_key(h)
            t = _norm_title(h.get("title"))
            prev = seen.get(k) or (by_title.get(t) if len(t) > 15 else None)
            if prev is not None:
                if h["source"] not in prev["source"].split("+"):
                    prev["source"] += "+" + h["source"]
                for f in ("doi", "arxiv", "year", "url"):
                    if not prev.get(f) and h.get(f):
                        prev[f] = h[f]
                if len(prev.get("snippet") or "") < 30 and h.get("snippet"):
                    prev["snippet"] = h["snippet"]
                seen.setdefault(k, prev)
                continue
            seen[k] = h
            if len(t) > 15:
                by_title[t] = h
            out.append(h)
    return out


# ---------------------------------------------------------------- local-first: our own corpus and the result cache

STOP = set("the and for with from that this into over under are was were has have its not but all any can "
           "via use using about between of on in to by an a is as at or".split())
LOCAL_GLOBS = ("*.md", "*.lean", "text.txt")


def local_roots():
    """(root, kind): library summaries/texts, work/ memos and fetched Lean, fetched Principia notes."""
    return [(paths.ROOT / "work", "work"), (paths.NOTES_CACHE, "note")]


def terms_of(q):
    out = []
    for w in re.findall(r"[\w+\-^']+", q.lower()):
        w = w.strip("-'")
        if len(w) >= 3 and w not in STOP and w not in out:
            out.append(w)
    return out or [q.lower().strip()]


def _grep_lines(terms, roots):
    """Yield (path, lineno, text) for lines containing any term (case-insensitive, fixed strings)."""
    import shutil
    import subprocess
    rg = shutil.which("rg")
    for root, _ in roots:
        if not root.exists():
            continue
        if rg:
            cmd = [rg, "-i", "-F", "-n", "--no-heading", "--with-filename", "--max-count", "400", "-M", "600",
                   "--max-columns-preview"]
            for g in LOCAL_GLOBS:
                cmd += ["-g", g]
            for t in terms:
                cmd += ["-e", t]
            r = subprocess.run(cmd + [str(root)], capture_output=True, text=True, errors="replace")
            for line in r.stdout.splitlines():
                parts = line.split(":", 2)
                if len(parts) == 3 and parts[1].isdigit():
                    yield parts[0], int(parts[1]), parts[2]
            continue
        import fnmatch
        for dp, _, fns in os.walk(root):
            for fn in fns:
                if not any(fnmatch.fnmatch(fn, g) for g in LOCAL_GLOBS):
                    continue
                fp = os.path.join(dp, fn)
                try:
                    with open(fp, errors="replace") as f:
                        k = 0
                        for i, line in enumerate(f, 1):
                            lo = line.lower()
                            if any(t in lo for t in terms):
                                k += 1
                                yield fp, i, line.rstrip("\n")[:600]
                                if k >= 400:
                                    break
                except OSError:
                    pass


def _note_unit(path, lineno, memo):
    """For a fetched notes page: (n-id, heading) of the note containing line lineno."""
    if path not in memo:
        heads, cur = [], None
        try:
            with open(path, errors="replace") as f:
                lines = f.read().splitlines()
        except OSError:
            lines = []
        for i, l in enumerate(lines, 1):
            if l.startswith("## "):
                cur = [i, None, l[3:].strip()]
                heads.append(cur)
            elif cur and cur[1] is None and i - cur[0] <= 4:
                m = re.search(r'id="(n-[0-9a-f]+)"', l)
                if m:
                    cur[1] = m.group(1)
        memo[path] = heads
    best = None
    for h in memo[path]:
        if h[0] <= lineno:
            best = h
        else:
            break
    return (best[1] or f"{os.path.basename(path)}:{best[0]}", best[2]) if best else (os.path.basename(path), "")


def _need(terms):
    return 1 if len(terms) <= 2 else (len(terms) + 1) // 2


def local_search(q, n=8, roots=None):
    """Rank local files / notes by the rarer query terms they contain; one hit per unit with its best line."""
    import math
    terms = terms_of(q)
    roots = roots or local_roots()
    units, memo = {}, {}
    for path, ln, text in _grep_lines(terms, roots):
        lo = text.lower()
        found = {t for t in terms if t in lo}
        if not found:
            continue
        if "notes_cache" in path:
            nid, head = _note_unit(path, ln, memo)
            key, title, ident = "note:" + nid, head or nid, nid
        else:
            rel = os.path.relpath(path, paths.ROOT)
            key, ident = "file:" + rel, f"{rel}:{ln}"
            m = re.search(r"library/([^/]+)/(text\.txt|summary\.md)$", rel)
            title = f"library:{m.group(1)} ({m.group(2)})" if m else rel
        u = units.setdefault(key, {"title": title, "id": ident, "terms": set(), "hits": 0, "best": (set(), ""),
                                   "ln": ln})
        u["terms"] |= found
        u["hits"] += 1
        if len(found) > len(u["best"][0]):
            u["best"] = (found, text.strip())
            if key.startswith("file:"):
                u["id"] = f"{os.path.relpath(path, paths.ROOT)}:{ln}"
    df = {t: sum(1 for u in units.values() if t in u["terms"]) for t in terms}
    need = _need(terms)
    scored = []
    for u in units.values():
        if len(u["terms"]) < need:
            continue
        idf = {t: 1.0 / math.log(2 + df[t]) for t in terms}
        # terms anywhere in the unit + terms together on one line (so a big paper text that merely
        # contains every word somewhere doesn't beat a memo line that is about the query)
        w = sum(idf[t] for t in u["terms"]) + 1.5 * sum(idf[t] for t in u["best"][0])
        scored.append((w, math.log(1 + u["hits"]), u))
    scored.sort(key=lambda x: (-x[0], -x[1]))
    out = []
    for _, _, u in scored[:n]:
        h = hit("LOCAL", u["title"], id=u["id"], snippet=u["best"][1])
        h["terms"] = sorted(u["terms"])
        out.append(h)
    return out


def cache_search(q, n=8):
    """Earlier API results (log/lit_cache) whose title/snippet contain enough of the query's terms."""
    terms = terms_of(q)
    need = max(_need(terms), -(-2 * len(terms) // 3))  # stricter than local: titles are short
    scored, seen = [], set()
    if not CACHE.exists():
        return []
    for f in CACHE.glob("*.json"):
        try:
            d = json.loads(f.read_text())
        except (OSError, ValueError):
            continue
        if time.time() - d.get("t", 0) > TTL:
            continue
        for h in d.get("hits") or []:
            blob = (h.get("title", "") + " " + h.get("snippet", "")).lower()
            k = sum(1 for t in terms if t in blob)
            dk = dedupe_key(h)
            if k >= need and dk not in seen:
                seen.add(dk)
                h = dict(h, source="CACHE:" + h.get("source", "?"))
                scored.append((k, sum(1 for t in terms if t in h.get("title", "").lower()), h))
    scored.sort(key=lambda x: (-x[0], -x[1]))
    return [h for _, _, h in scored[:n]]


# ---------------------------------------------------------------- output

def _authors(a):
    if not a:
        return "-"
    last = [x.split(",")[0].strip() if "," in x else x.split()[-1] if x.split() else x for x in a]
    return ", ".join(last[:2]) + ("+" if len(last) > 2 else "")


def fmt(h, width=100, snip=110):
    """One line per hit: [source] year authors: title | id | snippet."""
    ident = h.get("id") or h.get("url") or ""
    if h["source"] == "LOCAL":
        t = "" if ident.startswith(h["title"]) else h["title"][:80] + " | "
        return f"[LOCAL] {t}{ident} | {(h.get('snippet') or '')[:snip + 30]}"
    line = f"[{h['source']}] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} | {ident}"
    s = (h.get("snippet") or "")[:snip]
    return line + (f" | {s}" if s else "")


def ready(source):
    if source in KEYS:
        return "key configured" if key_for(source) else "no key configured"
    return "keyless"


def main(argv=None):
    ap = argparse.ArgumentParser(prog="principia lit", add_help=False)
    ap.add_argument("source")
    ap.add_argument("query", nargs="*")
    ap.add_argument("--n", type=int, default=8)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--refresh", action="store_true")
    ap.add_argument("--msc")
    ap.add_argument("--years")
    ap.add_argument("--recs", action="store_true")
    ap.add_argument("--cites", action="store_true")
    ap.add_argument("--snippets", action="store_true")
    ap.add_argument("--anon", action="store_true")
    ap.add_argument("--sources")
    ap.add_argument("--local-only", action="store_true")
    a = ap.parse_args(argv)
    if a.source == "sources":
        for s in SOURCES:
            print(f"{s:11s} {ready(s)}")
        return 0
    q = " ".join(a.query).strip()
    if not q:
        print("usage: principia lit <source>|all <query> [--n N] [--json]  (principia lit --help)", file=sys.stderr)
        return 2
    opts = {k: getattr(a, k) for k in OPT_KEYS}
    notes = []
    if a.source in ("local", "cache"):
        hits = local_search(q, a.n) if a.source == "local" else cache_search(q, a.n)
    elif a.source == "all":
        local_hits = local_search(q, min(a.n, 5)) + cache_search(q, min(a.n, 5))
        srcs = a.sources.split(",") if a.sources else ALL_DEFAULT + [s for s in ALL_KEYED if key_for(s)]
        bad = [s for s in srcs if s not in SOURCES]
        if bad:
            print(f"lit: unknown source(s) {bad}", file=sys.stderr)
            return 2
        per = max(3, a.n // 2 + 1)
        lists = {}

        def one(s):
            o = dict(opts)
            if s != "zbmath":
                o.pop("msc", None)
            return s, search(s, q, per, o, a.refresh)

        if a.local_only:
            srcs = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:  # different hosts; one call each
            futs = [ex.submit(one, s) for s in srcs]
            for f in futs:
                try:
                    s, hits = f.result()
                    lists[s] = hits
                except Unavailable as e:
                    notes.append(str(e))
                except Exception as e:  # noqa: BLE001  one failing source must not sink the fan-out
                    notes.append(f"{srcs[futs.index(f)]}: {type(e).__name__}: {str(e)[:120]}")
        have = {dedupe_key(h) for h in local_hits if h["source"].startswith("CACHE")}
        remote = [h for h in merge([lists[s] for s in srcs if s in lists]) if dedupe_key(h) not in have]
        hits = local_hits + remote[:a.n]
    else:
        if a.source not in SOURCES:
            print(f"lit: unknown source {a.source!r}; one of: all, local, cache, sources, {', '.join(SOURCES)}",
                  file=sys.stderr)
            return 2
        try:
            hits = search(a.source, q, a.n, opts, a.refresh)[:a.n]
        except Unavailable as e:
            print(str(e))
            return 0 if "no key configured" in str(e) else 1
        except urllib.error.HTTPError as e:
            print(f"{a.source}: HTTP {e.code} {e.reason}", file=sys.stderr)
            return 1
        except urllib.error.URLError as e:
            print(f"{a.source}: network error {e.reason}", file=sys.stderr)
            return 1
    if a.json:
        print(json.dumps({"query": q, "hits": hits, "notes": notes}, ensure_ascii=False))
    else:
        for h in hits:
            print(fmt(h))
        if not hits:
            print("(no hits)")
        for n_ in notes:
            print("note: " + n_)
    return 0
