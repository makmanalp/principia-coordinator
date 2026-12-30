"""lit: literature / math search over public APIs, cached, one line per hit.

usage: principia lit <source> <query> [--n N] [--json] [--short|--brief] [--no-enrich] [--refresh] [options]
       principia lit all <query>          fan-out over the literature sources, merged, deduped by DOI/arXiv id
       principia lit watch [query] [--source NAME] [--sync] [--status] [--changes] [--since YYYY-MM-DD] [--json]
                                          nightly research leads, local search by default (docs/RESEARCH-WATCH.md)
       principia lit local <query>        our own corpus only (no network): work/library summaries and paper
                                          texts, work/ memos and fetched Lean, log/notes_cache (Principia notes)
       principia lit cache <query>        earlier API results in log/lit_cache matching the query's words
       principia lit sources [--md [--write]|--json] list sources and whether each is ready (keys present?); --md the
                                          docs table, --json metadata + status (principia/litsrc/: one class each)
`all` is local-first: LOCAL hits (round-robin over the corpora library, notes, work, fc, oam; up to 5, but each
corpus with a hit shows its best one) and CACHE hits come first, then the remote sources. Every remote source that
returned anything shows at least its rank-1 hit; --n caps the extra hits beyond that floor (so output can exceed --n
when there are many sources), handed out round-robin from a source order rotated by a hash of the query. Hits
fetched but not shown are listed in a `more: arxiv +3, exa +4  (...)` line (`more (local): ...` for local); --json
has them in `hidden`. Shown/hidden counts per source go into the query log.
--local-only skips the remote sources. --no-notes drops log/notes_cache and work/ memos from LOCAL (keeps
work/library and the formal-conjectures clone): topic-first searching before reading our own notes.
Operators in the query (local/all/corpus): "a phrase" required, -word excluded, title:x author:x year:2000-2010 source:x kind:x.
Every query is appended to log/lit_queries.jsonl (ts, source, query, worker=$PRINCIPIA_WORKER; `all`: shown, hidden).
       principia lit audit --agent <agent-id> [--brief <file>]
                                          list a worker's searches from its transcript (WebSearch, lit, notes/feed
                                          search); flags verdict words, 5+ digit numbers, note ids, brief-echo share

Keyless sources:
  corpus      local prior-art index work/corpus/INDEX.jsonl (BM25 over title, abstract, numbered statements; phrase
              boost; statement hits get a bonus). Instant, no network, always first in `lit all`. --brief one line,
              --long adds statements+abstract, --fulltext greps work/library/<key>/text.txt of the hits. Missing
              index: one line, counted as skipped. `./p prior <n-id|"text">` ranks it against a note's claims/constants
  arxiv       arXiv API (Atom; >=3 s between calls). Field prefixes work: ti: au: abs: cat:
  zbmath      zbMATH Open (classic literature). --msc 11B83 (Collatz/3x+1), --years 1970-1990;
              zbMATH syntax works in the query: au: ti: py: cc: & | ! "phrase"
  mo, mse     MathOverflow / Math.SE (Stack Exchange excerpts; honours `backoff`)
  oeis        OEIS search (sequences, or words). Often behind a Cloudflare challenge: then says so
  crossref    Crossref works (DOI metadata). Polite pool if [lit] crossref_mailto is set
  loogle      Loogle: Lean/Mathlib search by name and type pattern (e.g. "Nat.Prime, Nat.factorial")
  leansearch  LeanSearch: natural-language Mathlib search
  fc          google-deepmind/formal-conjectures, plain-text grep over a local snapshot of its .lean files
              (declaration names + docstrings). `lit sync --only fc` (or `lit fc --sync`) fetches it into
              ~/.cache/principia/formal-conjectures (env PRINCIPIA_EXT_DIR overrides the parent dir).
              Not network, not cached; `lit local` and `lit all` include it once the clone exists
  oam         openai/math (OpenAI model-written manuscripts, unrefereed): grep over a local snapshot of its
              md + tex files only (never PDFs; `lit sync --only oam`, ~1 GB download, ~150 MB kept, into
              ~/.cache/principia/openai-math). Hits: path:line, manuscript title and date, snippet, GitHub link.
              history.md / CONTENTS.md hits name the manuscript. Like fc: not cached, in `lit local`/`all` once synced
  reservoir   Lean package registry (reservoir.lean-lang.org): package names, descriptions, keywords. The site
              has no search API (the package list is baked into its JS bundle), so the first use downloads that
              ~50 MB bundle once and keeps a slim index in log/lit_cache for 7 days. `owner/name` queries use
              the small per-package JSON API instead. `lit all` uses it only when the index is already cached
  anon        anonymath.ai (AI-generated math archive, unrefereed; Astra review per paper). Read-only GET: query ->
              /api/search (5 items, no paging); --msc/--from/--to (or empty query) -> cursor-paged listing up to
              --limit/--n. `--show ID`: abstract, PDF + review links, short Astra correctness/related-work extract,
              cite line. Not in `lit all`
  palomar     Palomar registry of Lean-checked results (CC0; comparator-checked, statement unreviewed). --msc 11B83,
              --repo owner/repo, --since YYYY-MM-DD; follows the cursor until --n hits
  lts         Left to Solve problem index (title, origin fc/MO/OEIS/..., open/claimed/solved); /api/problems only
  sc          solved-conjectures (1337isnot1337/solved-conjectures, itsdavis.com/solved-conjectures; AI-curated,
              unrefereed): index parsed from the repo's CONTENTS.md alone (one conditional GET, ETag; auto-refresh
              12 h; no clone, no page scraping). Hits: title, verdict (solved/partial/consequence/supplement) + Lean
              column, area, statement, site link. --status substr; `lit sc --sync`; `lit sc --show <slug>` prints
              that result's README (raw, cached). In `lit all`
  stacks      Stacks Project (de Jong et al., GFDL) with AxiomMath Lean formalization; Core = human-reviewed,
              Frontier = AI-written, unreviewed. One card per tag (statement, chapter, field, Lean declarations
              with module and Core/Frontier, file dates, tag page) in work/corpus/stacks_cards.jsonl; offline.
              `lit stacks --sync` streams both repos (no clone on disk, ~400 MB download), rewrites the cards and
              work/corpus/stacks_new.md (new/promoted tags since the last sync). --status core|frontier|formalized|
              unformalized|lemma|theorem|definition|section. Search matches labels, statements and Lean names.
              In `lit all`
  aac         Alpoge-Anonymous-Claude Lean results (math.mit.edu/~drew/alpoge-anon-claude; verified by Sutherland;
              Apache-2.0 repo). Lean-checked with the three standard axioms, but whether the statements match the
              intended mathematics is not settled. Cards in work/corpus/aac_cards.jsonl (41 published statements,
              further theorems, ~30 most-referenced shared structures, Formal Conjectures bridges) with field and
              topic tags (abc, heights, s-unit, ...); searchable offline. `lit aac --sync` rebuilds from the pages
              (>= 1 s apart, raw data in the lit cache). --status statement|further|structure|bridge. CAUTION: the
              readable edition's names had collisions across namespaces (e.g. LogRadicalBoundAbove is in fact a
              LOWER bound on log rad(abc)); prefer the published statement names. In `lit all`
  ghrepo      GitHub repository search (gh api search/repositories): stars, updated, license (NO LICENSE flagged),
              topics, description. --owner O, --topic T, --lang L, --sort stars|updated. In `lit all`
  axiom       gh code search on the AxiomMath org, .lean files (like tc; needs authenticated `gh`)
  pa          ProofAtlas (proofatlas.ai; AI-produced, claims unrefereed): open conjectures, research workspaces,
              Lean formalization pages. No API: `lit pa --sync` reads sitemap.xml into a slim URL+slug-title index
              (log/lit_cache, 7 days, refreshed automatically when older); a query matches slugs/titles, then fetches
              the top hits' pages (cached 7 days, >= 1 s apart) for <title>, meta description and a snippet.
              Pages are stored as cleaned text (nav/header/footer/aside dropped, <main>/<article> preferred,
              boilerplate lines shared by >50% of cached pages removed). `lit pa --crawl [--limit N]` fetches all
              indexed pages (resumable, >= 1 s apart; set PRINCIPIA_LIT_CACHE to share one cache across worktrees);
              queries then score on title + body term frequency, with slug/title fallback for uncrawled pages, and
              the snippet is the best-matching sentence(s). Page HTML is untrusted data: parsed only.
              `lit all` uses it only once the index is cached
Key-ready sources (principia.toml [lit] or env; otherwise one "no key configured" line):
  s2          Semantic Scholar search          (s2_key / S2_API_KEY). --recs <paperId|arXiv:..|DOI:..>
              papers like this; --cites <id> citing papers; --snippets full-text snippet search
  cites       works citing <DOI|arXiv id|W-id|title> (OpenAlex, keyless; --sort cited|date)
  refs        works that <id|title> cites (OpenAlex, keyless; one batched call)
  openalex    OpenAlex works search            (openalex_key / OPENALEX_API_KEY). --cites <W-id> citing works
  exa         Exa search, category research paper (exa_key / EXA_API_KEY)
  --slow      patient mode (or PRINCIPIA_LIT_SLOW=1): pacing x3 (>= 3 s per host), 429/503 retried 3x
              (Retry-After <= 120 s, else 10/30/90 s); `all` stays parallel across hosts; use after any 429 or for long runs
  --anon      s2/openalex without a key (shared anonymous pool; s2 often answers 429)

Options: --deadline SECONDS (`all`: overall limit, default 60, --slow 240; unfinished sources are skipped as timeout)  --sync (fc, oam: clone/update the local copy; pa: refresh the sitemap index; copies older than 12 h are pulled automatically, 20 s cap)  --n N (default 8)  --json (machine output)  --refresh (skip the cache)
`all` uses arxiv, zbmath, mo, crossref (+ s2, openalex, exa when keys are configured; fc, oam if cloned; reservoir, pa if their index is cached); --sources a,b,c overrides.
Every gh-backed source (gh, tc, axiom, ghrepo, fc/oam fallback) shares one GitHub budget per bucket (code search 10/min,
search 30/min, core by `gh api rate_limit`) in log/lit_cache/gh_budget.json, across processes; spent: skipped as
rate-limited (--slow waits for the reset, at most 90 s).
Cache: log/lit_cache/ (7 days). Keys are sent only in headers, never printed, logged or cached.
"""
import pathlib
import argparse
import concurrent.futures  # noqa: F401
import contextlib
import dataclasses
import gzip
import hashlib
import html
import json
import os
import re
import shutil
import socket
import subprocess
from principia import flags
import sys
import tarfile
import textwrap
import threading
import time
import tomllib
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
from pathlib import Path

try:
    import fcntl
except ImportError:  # pragma: no cover  (non-POSIX: the budget is then per process only)
    fcntl = None

from principia import hexagon, pacer, paths, textfold
from principia.litkit import net

CACHE = paths.data_path("lit_cache")
TTL = 7 * 86400
UA = "principia-lit/0.1 (research literature search)"
PACE = {"palomar": 1.0, "lts": 1.0, "hex": pacer.HOSTS["hexagonmath.org"], "rst": 1.0, "anon": 1.0, "gh": 6.5, "ghrepo": 2.0, "sc": 1.0, "aac": 1.0, "codeload.github.com": 1.0, "api.github.com": 1.0, "raw.githubusercontent.com": 0.2, "proofatlas": 1.0, "ccchallenge": 1.0, "mathdiscoveries": 0.5, "arxiv": pacer.HOSTS["export.arxiv.org"], "oeis": 1.0, "leansearch": 10.0, "s2": pacer.HOSTS["api.semanticscholar.org"], "se": 0.5}  # min seconds between calls per host
KEYS = {"s2": ("s2_key", ["S2_API_KEY", "SEMANTIC_SCHOLAR_API_KEY"]),
        "openalex": ("openalex_key", ["OPENALEX_API_KEY"]),
        "exa": ("exa_key", ["EXA_API_KEY"])}
ALL_DEFAULT = ["arxiv", "zbmath", "mo", "crossref"]
ALL_KEYED = ["s2", "openalex", "exa"]
SLEEP = time.sleep  # tests patch this
OFFLINE = [False]  # `lit local`: fetch() refuses, so cached indexes are used as they are
SLOW_FLAG = False  # set by --slow
SLOW_MULT, SLOW_MIN_GAP = 3.0, 3.0  # --slow: PACE x3, never under 3 s between calls to one host
SLOW_BACKOFF = (10, 30, 90)  # --slow: waits before retry 1..3 when no Retry-After
SLOW_RETRY_AFTER_CAP = 120
WAITED = [0.0]  # total seconds slept by pacing/backoff (for the --slow summary)
RATE_LIMITED = []  # sources/hosts that stayed 429 in normal mode (for the hint)


def slow():
    return SLOW_FLAG or flags.get("PRINCIPIA_LIT_SLOW")


def _sleep(sec):
    if sec > 0:
        WAITED[0] += sec
        SLEEP(sec)


class Unavailable(Exception):
    """A source can't answer right now (no key, blocked, quota). Message is one user-facing line.
    `code` (one of REASONS) says why; `text` overrides the short human text. Both optional: classify() falls
    back to reading the message."""

    def __init__(self, msg="", code=None, text=None):
        super().__init__(msg)
        self.code, self.text = code, text


REASONS = {"no-gh": "gh not installed", "gh-auth": "gh not logged in", "no-clone": "no local clone",
           "no-key": "no key", "rate-limited": "rate-limited", "auth-required": "auth required",
           "network": "network error", "site-changed": "site changed", "not-cached": "index not cached",
           "timeout": "timeout"}
REASON_ORDER = ("no-gh", "gh-auth", "no-clone", "no-key", "not-cached", "auth-required", "rate-limited",
                "network", "site-changed", "timeout", "other")


def _code_from_message(msg):
    m = msg.lower()
    if "no local clone" in m or "no local snapshot" in m:
        return "no-clone"
    if "no key" in m or "needs a key" in m:
        return "no-key"
    if "could not run gh" in m or "gh: not installed" in m:
        return "no-gh"
    if "auth login" in m or "not logged" in m or "http 401" in m or "bad credentials" in m:
        return "gh-auth" if m.startswith("gh") else "auth-required"
    if "needs authentication" in m or "auth required" in m:
        return "auth-required"
    if "rate limit" in m or "http 429" in m or "too many requests" in m or "rate-limited" in m:
        return "rate-limited"
    if "site changed" in m or "not valid xml" in m or "unreadable output" in m or "not found in the site" in m \
            or "lists no pages" in m or "cloudflare" in m:
        return "site-changed"
    if "not cached" in m:
        return "not-cached"
    if any(w in m for w in ("timed out", "timeout", "name resolution", "connection", "network")):
        return "network"
    return "other"


def classify(source, exc):
    """Any exception from a source -> (code, short human text). One place for the whole reason vocabulary."""
    if isinstance(exc, Unavailable):
        code = exc.code or _code_from_message(str(exc))
        text = exc.text
    elif isinstance(exc, urllib.error.HTTPError):
        code = ("rate-limited" if exc.code == 429 else "auth-required" if exc.code in (401, 403)
                else "network" if exc.code in (502, 503, 504) else "other")
        text = None if code != "other" else f"HTTP {exc.code}"
    elif isinstance(exc, (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError)):
        code, text = "network", None
    elif isinstance(exc, ValueError) and "json" in type(exc).__name__.lower():
        code, text = "site-changed", None
    else:
        code, text = "other", None
    if text is None:
        if code == "other":
            msg = str(exc) or type(exc).__name__
            if msg.startswith(source + ":"):
                msg = msg[len(source) + 1:].strip()
            text = _clean(msg, 60)
        elif code == "rate-limited":
            text = "rate-limited" if (slow() or source in ("gh", "tc", "axiom", "ghrepo", "fc", "oam")) \
                else "rate-limited: retry with --slow"
        elif code == "not-cached":
            text = f"index not cached: run lit {source} once"
        else:
            text = REASONS[code]
    return code, text


STRICT_SOURCES = ("all", "arxiv", "zbmath", "mse")


def long_query_hint(q, source, limit=5):
    """A one-line hint when an unstructured query has more than `limit` unquoted words and a source that
    first ANDs every word (arxiv, zbmath, mse) is in play; "" otherwise."""
    if source not in STRICT_SOURCES or STRUCTURED.search(q):
        return ""
    loose = [w for w in words_of(q) if not w.startswith('"')]
    if len(loose) <= limit:
        return ""
    return (f"hint: {len(loose)} keywords; arxiv/zbmath/mse first require EVERY word, then fall back to a broad "
            f"'first name-like word AND any other'. Prefer 3-5 keywords, the topic word first, \"quoted phrases\" "
            f"or field syntax (zbmath au:/ti:); keep long natural-language queries for mo/s2/exa.")


def skipped_entry(source, exc):
    code, text = classify(source, exc)
    return {"source": source, "code": code, "text": text}


def _fan_out(srcs, one, deadline, workers=4):
    """Run one(s) -> (s, result|Exception) for each source on daemon threads (so a hung source can't block exit);
    return {source: result} for those finished within `deadline` seconds. Missing key = still running."""
    import queue
    todo, out = queue.Queue(), {}
    for s in srcs:
        todo.put(s)

    def work():
        while True:
            try:
                s = todo.get_nowait()
            except queue.Empty:
                return
            k, res = one(s)
            out[k] = res

    for _ in range(min(workers, len(srcs))):
        threading.Thread(target=work, daemon=True).start()
    end = time.monotonic() + deadline
    while len(out) < len(srcs) and time.monotonic() < end:
        time.sleep(0.02)
    return dict(out)


def fan_summary(srcs, skipped, secs):
    """One compact progress line for `lit all` (+ a dict for --json). Only sources actually queried count."""
    ran = set(srcs)
    sk = [e for e in skipped if e["source"] in ran]
    to = [e["source"] for e in sk if e["code"] == "timeout"]
    other = [e for e in sk if e["code"] != "timeout"]
    parts = [f"{len(srcs)} sources", f"{len(srcs) - len(sk)} answered"]
    if other:
        by = {}
        for e in other:
            by.setdefault(e["code"], []).append(e["source"])
        parts.append(f"{len(other)} skipped (" + "; ".join(f"{c}: {', '.join(v)}" for c, v in by.items()) + ")")
    if to:
        parts.append(f"{len(to)} timeout ({', '.join(to)})")
    return {"sources": len(srcs), "answered": len(srcs) - len(sk), "skipped": [e["source"] for e in other],
            "timeout": to, "seconds": round(secs, 1), "line": "lit all: " + ", ".join(parts) + f" in {secs:.0f} s"}


def skipped_line(entries):
    """[{source, code, text}] -> `skipped: a, b (text) · c (text)`; sources sharing code+text are grouped."""
    groups = {}
    for e in entries:
        groups.setdefault((e["code"], e["text"]), []).append(e["source"])
    order = sorted(groups, key=lambda k: (REASON_ORDER.index(k[0]) if k[0] in REASON_ORDER else 99, k[1]))
    return "skipped: " + " · ".join(f"{', '.join(groups[k])} ({k[1]})" for k in order) if entries else ""


# ---------------------------------------------------------------- config (keys never leave this module)

def _conf():
    path = paths.data_path("config", quiet=True)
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
    path = flags.get("PRINCIPIA_SECRETS_ENV") or SECRETS_ENV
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

_OPENER = net.build_opener()


def _urlopen(req, timeout):
    """Single network entry point (tests replace it). Returns (status, headers, body bytes)."""
    with _OPENER.open(req, timeout=timeout) as r:
        raw = r.read()
        if r.headers.get("Content-Encoding") == "gzip":
            raw = gzip.decompress(raw)
        return r.status, r.headers, raw


MAX_PACE_WAIT = 60.0  # longest a lit call waits for a host that is backing off before reporting rate-limited


def _pacer():
    return pacer.Pacer(sleep=_sleep)


def _pace(host_key):
    """Keep >= PACE[host_key] seconds between calls and honour a host's backoff, across processes and threads
    (principia/pacer.py, shared with the corpus refresh)."""
    gap = PACE.get(host_key)
    if slow():
        gap = max(SLOW_MIN_GAP, (gap or 0) * SLOW_MULT)
    p, host = _pacer(), pacer.host_of(host_key)
    if not gap and not p.penalised(host):
        return
    patience = pacer.CAP if slow() else MAX_PACE_WAIT
    if not p.wait(host, gap=gap or 0.0, deadline=time.time() + patience + (gap or 0)):
        raise Unavailable(f"{host}: backing off after HTTP 429/503; try again later", code="rate-limited")


def fetch(url, *, data=None, headers=None, pace=None, timeout=40, tries=4):
    """GET (or POST JSON when data is given) -> body bytes. Exponential backoff on 429/503/network errors.
    Error messages never include headers (where keys live)."""
    if OFFLINE[0]:
        raise urllib.error.URLError("offline (lit local never uses the network)")
    h = {"User-Agent": UA, "Accept": "application/json", "Accept-Encoding": "gzip"}
    h.update(headers or {})
    body = None
    if data is not None:
        body = json.dumps(data).encode()
        h["Content-Type"] = "application/json"
    sl = slow()
    if sl:
        tries = len(SLOW_BACKOFF) + 1  # at most 3 retries per request
    delay = 2.0
    host = pace or urllib.parse.urlsplit(url).netloc

    def backoff(attempt, e=None):
        if sl:
            wait = SLOW_BACKOFF[attempt]
            ra = ((e.headers or {}).get("Retry-After") if e is not None and e.headers else None)
            if ra and str(ra).strip().isdigit():
                wait = min(float(ra), SLOW_RETRY_AFTER_CAP)
            return wait
        ra = (e.headers or {}).get("Retry-After") if e is not None and e.headers else None
        return float(ra) if ra and str(ra).isdigit() and float(ra) <= 60 else delay

    for attempt in range(tries):
        if pace or sl or _pacer().penalised(pacer.host_of(host)):
            _pace(host)
        req = urllib.request.Request(url, data=body, headers=h, method="POST" if body is not None else "GET")
        try:
            out = _urlopen(req, timeout)[2]
            _pacer().ok(pacer.host_of(host))
            return out
        except urllib.error.HTTPError as e:
            if e.code in (429, 503) and attempt < tries - 1:
                delay_s = backoff(attempt, e)
                e.close()
                _sleep(delay_s)
                delay *= 2
                continue
            if e.code in (429, 503):  # given up: later calls and other processes back off too
                _pacer().penalise(pacer.host_of(host), pacer.retry_after(e.headers))
            if e.code == 429:
                if sl:
                    print(f"{host}: still HTTP 429 after {tries - 1} slow retries; giving up on this source",
                          file=sys.stderr)
                elif host not in RATE_LIMITED:
                    RATE_LIMITED.append(host)
            raise
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError):
            if attempt < tries - 1:
                _sleep(backoff(attempt))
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


ABSTRACT_MAX = 1500


def _abstract(s):
    """Full abstract text, cleaned (tags and entities stripped, whitespace collapsed), capped; never invented."""
    blk = r"</?(?:jats:)?(?:title|p|sec|br)\b[^>]*>"  # JATS block tags: keep word gaps; some feeds double-escape them
    s = _clean(re.sub(blk, " ", html.unescape(re.sub(blk, " ", s or ""))))
    s = re.sub(r"^(abstract|summary)\s*[:.]?\s+", "", s, flags=re.I)
    if len(s) > ABSTRACT_MAX:
        s = s[:ABSTRACT_MAX].rsplit(" ", 1)[0] + "\u2026"
    return s


def preview(text, n=280):
    """text cut at a word boundary within n chars (with an ellipsis when cut)."""
    text = (text or "").strip()
    if len(text) <= n:
        return text
    return text[:n].rsplit(" ", 1)[0].rstrip(" ,;:.") + "\u2026"


def openalex_abstract(inv):
    """OpenAlex ships abstracts as an inverted index {word: [positions]}; rebuild the text."""
    pos = {i: w for w, ps in (inv or {}).items() for i in ps}
    return " ".join(pos[i] for i in sorted(pos))


def hit(source, title, *, year=None, authors=(), id=None, url=None, doi=None, arxiv=None, snippet="", abstract=""):
    if doi:
        doi = re.sub(r"^https?://(dx\.)?doi\.org/", "", doi).lower()
    if arxiv:
        arxiv = re.sub(r"v\d+$", "", re.sub(r"^(https?://arxiv\.org/abs/|arXiv:)", "", arxiv, flags=re.I))
    return {"source": source, "year": int(year) if year and str(year)[:4].isdigit() else None,
            "authors": [a for a in authors if a][:6], "title": _clean(title),
            "id": id or (f"arXiv:{arxiv}" if arxiv else (f"doi:{doi}" if doi else url)),
            "url": url, "doi": doi, "arxiv": arxiv, "snippet": _clean(snippet, 300),
            "abstract": _abstract(abstract)}


# ---------------------------------------------------------------- date windows (--years, --from, --to)

def parse_years(spec):
    """'1970-1990', '1985', '1990-', '-1990', '1990..2000', '1990:' -> (lo, hi) with None for an open end; None when empty.
    Raises ValueError on anything else (a typo must not silently mean 'no filter')."""
    if not spec:
        return None
    m = re.fullmatch(r"\s*(\d{4})?\s*(?:(?:-|:|\.\.)\s*(\d{4})?)?\s*", str(spec))
    if not m or not (m.group(1) or m.group(2)):
        raise ValueError(f"--years {spec!r}: expected YYYY, YYYY-YYYY, YYYY- or -YYYY")
    lo, hi = m.group(1), m.group(2)
    if lo and hi is None and re.fullmatch(r"\s*\d{4}\s*", str(spec)):
        hi = lo
    return (int(lo) if lo else None, int(hi) if hi else None)


def year_window(o):
    """The year window of a command's options: --years, narrowed by the years of --from / --to. None when unfiltered."""
    lo, hi = parse_years(o.get("years")) or (None, None)
    for key, side in (("date_from", 0), ("date_to", 1)):
        m = re.match(r"(\d{4})", str(o.get(key) or ""))
        if m:
            y = int(m.group(1))
            if side == 0:
                lo = y if lo is None else max(lo, y)
            else:
                hi = y if hi is None else min(hi, y)
    return None if lo is None and hi is None else (lo, hi)


def window_text(win):
    return f"{win[0] or ''}-{win[1] or ''}" if win[0] != win[1] else str(win[0])


def filter_years(hits, win):
    """Post-hoc year filter for live hits -> (kept, outside_count, undated_count). A hit with no year (code, Lean files,
    forum threads) cannot be in a year window, so it is dropped and counted; the caller says so."""
    if not win:
        return list(hits), 0, 0
    kept, outside, undated = [], 0, 0
    for h in hits:
        y = h.get("year")
        if y is None:
            undated += 1
        elif (win[0] is None or y >= win[0]) and (win[1] is None or y <= win[1]):
            kept.append(h)
        else:
            outside += 1
    return kept, outside, undated


def arxiv_date_clause(o):
    """arXiv's own submittedDate range for --years/--from/--to ('' when none): the API filters server-side."""
    win = year_window(o)
    if not win:
        return ""
    lo = re.sub(r"\D", "", str(o.get("date_from") or ""))[:8].ljust(8, "0") if o.get("date_from") else None
    hi = re.sub(r"\D", "", str(o.get("date_to") or ""))[:8] if o.get("date_to") else None
    a = (lo if lo and len(lo) == 8 and not lo.endswith("00") else (f"{win[0]}0101" if win[0] else "19910101")) + "0000"
    b = (hi if hi and len(hi) == 8 else (f"{win[1]}1231" if win[1] else "20991231")) + "2359"
    if win[0] and lo and lo[:4] < str(win[0]):  # --years narrows --from
        a = f"{win[0]}0101" + "0000"
    if win[1] and hi and hi[:4] > str(win[1]):
        b = f"{win[1]}1231" + "2359"
    return f"submittedDate:[{a} TO {b}]"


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
    clause = arxiv_date_clause(o)

    def run(sq):
        if clause:
            sq = f"({sq}) AND {clause}"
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
                       snippet=e.findtext("a:summary", "", ATOM), abstract=e.findtext("a:summary", "", ATOM)))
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
            e.close()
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
        revs = [_zb(e.get("text")) for e in r.get("editorial_contributions") or []]  # author summary / review
        absr = next((t for t in revs if t), "")
        out.append(hit("zbmath", title, year=r.get("year"), authors=authors,
                       id=f"zbl:{r.get('identifier')}", url=r.get("zbmath_url"), doi=links.get("doi"),
                       arxiv=links.get("arxiv"), snippet=f"[{msc}] {kw} | {src}" if kw else f"[{msc}] {src}", abstract=absr))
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
            raise Unavailable(f"{label}: {d.get('error_name')} {d.get('error_message')}",
                              "rate-limited" if "throttle" in str(d.get("error_name")) else None)
        bodies = {}
        qids = sorted({str(it["question_id"]) for it in d.get("items") or []
                       if it.get("item_type", "question") == "question" and it.get("question_id")})
        if qids:
            try:
                bd = fetch_json(f"https://api.stackexchange.com/2.3/questions/{';'.join(qids)}?" + _q(
                    {"site": site, "filter": "withbody", "pagesize": len(qids)}), pace="se")
                bodies = {str(x.get("question_id")): x.get("body") for x in bd.get("items") or []}
            except (urllib.error.URLError, ValueError, OSError):
                pass  # the excerpt still stands
        base = "https://mathoverflow.net" if site == "mathoverflow" else "https://math.stackexchange.com"
        out = []
        for it in d.get("items") or []:
            qid = it.get("question_id")
            kind = it.get("item_type", "question")
            url = f"{base}/a/{it['answer_id']}" if kind == "answer" and it.get("answer_id") else f"{base}/q/{qid}"
            yr = time.gmtime(it["creation_date"]).tm_year if it.get("creation_date") else None
            out.append(hit(label, it.get("title", ""), year=yr, id=f"{label}:{qid}" + ("a" if kind == "answer" else ""),
                           url=url, snippet=f"({kind}, score {it.get('score', 0)}) {it.get('excerpt', '')}",
                           abstract=(bodies.get(str(qid)) if kind == "question" else None) or it.get("excerpt", "")))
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
        raise Unavailable("oeis: got an HTML page instead of JSON (Cloudflare challenge?); use WebFetch", "site-changed")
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
    win = year_window(o)
    if win:  # Crossref's own date filter
        p["filter"] = ",".join(x for x in (f"from-pub-date:{win[0]}" if win[0] else "",
                                           f"until-pub-date:{win[1]}" if win[1] else "") if x)
    d = fetch_json("https://api.crossref.org/works?" + _q(p))
    out = []
    for r in (d.get("message") or {}).get("items") or []:
        yr = (((r.get("issued") or {}).get("date-parts") or [[None]])[0] or [None])[0]
        doi = r.get("DOI")
        where = "; ".join(r.get("container-title") or []) or r.get("type", "")
        out.append(hit("crossref", " ".join(r.get("title") or [""]), year=yr,
                       authors=[a.get("family") or a.get("name") for a in r.get("author") or []],
                       doi=doi, arxiv=_arxiv_from_doi(doi), url=f"https://doi.org/{doi}",
                       snippet=where, abstract=r.get("abstract") or ""))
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


# ---------------------------------------------------------------- local Lean corpora (fc) and Reservoir

FC_REPO = "https://github.com/google-deepmind/formal-conjectures"
FC_BRANCH = "main"
RESERVOIR = "https://reservoir.lean-lang.org"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\s+([^\s:({\[]+)")


def ext_dir():
    """Parent directory for local snapshots of external corpora (env PRINCIPIA_EXT_DIR overrides)."""
    return os.path.expanduser(flags.get("PRINCIPIA_EXT_DIR") or "~/.cache/principia")


def fc_dir():
    return os.path.join(ext_dir(), "formal-conjectures")


def _dir_size(p):
    tot = 0
    for dp, _, fns in os.walk(p):
        for fn in fns:
            try:
                tot += os.lstat(os.path.join(dp, fn)).st_size
            except OSError:
                pass
    return tot


STAMP = ".principia-sync"
_autosynced = set()


def _now():
    return time.time()


def _stamp_age_h(d):
    """Hours since the last successful sync (inf if never stamped)."""
    try:
        return (_now() - float(open(os.path.join(d, STAMP)).read().strip())) / 3600
    except (OSError, ValueError):
        return float("inf")


FC_KEEP_EXT = (".lean", ".md", ".tex")


def fc_keep(rel):
    """Files of formal-conjectures that search reads (declarations, docs, text)."""
    return rel.endswith(FC_KEEP_EXT) or rel.endswith("/text.txt")


def oam_keep(rel):
    """openai/math: md + tex only, never lean/ (~210k Lean files) or verification/ data (and no ~1 GB of PDFs)."""
    return rel.endswith(OAM_TEXT) and not rel.startswith("lean/") and "/verification/" not in rel


def _snapshot_sync(label, d, repo, keep, max_mb, free_floor_gb=None, units_dir=None):
    """Replace the local snapshot of `repo` in d (one status line). The old copy (a legacy git clone too) stays until the
    new one is complete; then it is deleted. Disk need is checked by lit_cover before the step, not here."""
    from principia import ghsnap
    if os.path.basename(d) not in ("formal-conjectures", "openai-math", "formal-math"):  # we only ever replace our own cache dirs
        return f"{label}: refusing to replace {d}"
    legacy = os.path.isdir(os.path.join(d, ".git"))
    notes = []
    try:
        m = ghsnap.refresh(repo, d, keep, max_mb=max_mb, say=notes.append, units_dir=units_dir)
    except ghsnap.SnapshotError as e:
        return f"{label}: sync failed: {e}"
    head = f"{label}: " + {"incremental": "incremental update to", "unchanged": "unchanged at"}.get(m.get("mode"), "snapshot")
    line = (f"{head} {m['commit'][:10] or '?'} of {repo}: {m['files']} files, {m['size_mb']:.0f} MB in {d}"
            + (" (replaced the git clone)" if legacy else "") + f"; downloaded {m.get('downloaded_bytes', 0):,} bytes")
    ch = m.get("changes")
    if ch is not None:
        line += f"; changes +{len(ch['added'])} ~{len(ch['modified'])} -{len(ch['removed'])}"
        new_titles = snapshot_news(label, ch)
        if new_titles:
            line += "; new: " + ", ".join(new_titles[:5]) + (f" (+{len(new_titles) - 5} more)" if len(new_titles) > 5 else "")
        write_new_report(label, repo, m, ch, new_titles)
    return "; ".join(notes + [line]) if notes else line


def snapshot_news(label, ch):
    """Short names of what is new: oam manuscripts (preprint folders with no kept file before), fc new files."""
    if label == "fm":
        return sorted({r.split("/")[0] for r in ch["added"] if "/" in r})
    if label == "oam":
        units = {}
        for rel in ch["added"]:
            key, title, date = _oam_unit(rel)
            if key.startswith("preprints/"):
                units[key] = f"{title} ({date})" if date else title
        return sorted(units.values())
    return [r.rsplit("/", 1)[-1] for r in ch["added"] if r.endswith(".lean")]


NEW_DIR = None  # tests point this elsewhere; default work/corpus


def write_new_report(label, repo, m, ch, news):
    """Append a dated section to work/corpus/<label>_new.md when something changed (never records an empty diff)."""
    if not (ch["added"] or ch["modified"] or ch["removed"]):
        return
    from principia import paths
    d = NEW_DIR or str(paths.ROOT / "work" / "corpus")
    if not os.path.isdir(d):
        return
    p = os.path.join(d, f"{label}_new.md")
    cap = lambda xs: "\n".join(f"  - {x}" for x in xs[:40]) + (f"\n  - ... +{len(xs) - 40} more" if len(xs) > 40 else "")
    sec = [f"## {m['date']} - {repo} @ {m['commit'][:10]} ({m.get('mode')})", "",
           f"- added {len(ch['added'])}, modified {len(ch['modified'])}, removed {len(ch['removed'])} kept files"]
    if news:
        sec += ["- new:", cap(news)]
    sec.append("")
    head = "" if os.path.exists(p) else f"# {label}: what changed in each snapshot refresh\n\nNewest section first.\n\n"
    old = pathlib.Path(p).read_text() if head == "" else ""
    if old:
        i = old.index("\n## ") + 1 if "\n## " in old else len(old)
        old = old[:i] + "\n".join(sec) + "\n" + old[i:]
    else:
        old = head + "\n".join(sec) + "\n"
    with open(p, "w") as f:
        f.write(old)


def snapshot_hint(label, d):
    """Search-time note (stderr, once per process) when a snapshot is past its TTL. Never fetches."""
    from principia import ghsnap, lit_cover
    if label in _autosynced or not os.path.isdir(d):
        return
    age = ghsnap.age_days(d, _now())
    if age is not None and age > lit_cover.STALE_DAYS:
        _autosynced.add(label)
        print(f"{label}: snapshot {age:.0f} d old (TTL {lit_cover.STALE_DAYS}); refresh with ./p lit sync --only {label}",
              file=sys.stderr)


autosync = snapshot_hint  # kept name: local_roots/src_* call it


def fc_sync():
    """Snapshot formal-conjectures (tarball, no .git); returns one status line."""
    return _snapshot_sync("fc", fc_dir(), "google-deepmind/formal-conjectures", fc_keep, 100)


def _fc_units(root):
    """Yield (relpath, lineno, name, docstring) for every declaration in the clone's .lean files."""
    for dp, dn, fns in os.walk(root):
        dn[:] = [x for x in dn if not x.startswith(".") and x != ".lake"]
        for fn in sorted(fns):
            if not fn.endswith(".lean"):
                continue
            fp = os.path.join(dp, fn)
            try:
                lines = pathlib.Path(fp).read_text(errors="replace").splitlines()
            except OSError:
                continue
            rel = os.path.relpath(fp, root)
            for i, line in enumerate(lines):
                m = DECL.match(line)
                if not m:
                    continue
                doc, j = "", i - 1
                while j >= 0 and (lines[j].lstrip().startswith("@[") or not lines[j].strip()) and i - j < 4:
                    j -= 1
                if j >= 0 and lines[j].rstrip().endswith("-/"):
                    k = j
                    while k >= 0 and "/--" not in lines[k] and "/-" not in lines[k] and j - k < 40:
                        k -= 1
                    doc = " ".join(lines[max(k, 0):j + 1])
                    doc = re.sub(r"/--?|-/", " ", doc)
                yield rel, i + 1, m.group(2), re.sub(r"\s+", " ", doc).strip()


def src_fc(q, n, o):
    root = fc_dir()
    if not os.path.isdir(root):
        raise Unavailable("fc: no local snapshot; run `./p lit sync --only fc` first (small)", "no-clone")
    autosync("fc", root)
    terms = terms_of(q)
    need = _need(terms)
    scored = []
    for rel, ln, name, doc in _fc_units(root):
        nl, dl, pl = name.lower(), doc.lower(), rel.lower()
        found = {t for t in terms if t in nl or t in dl or t in pl}
        if len(found) < need:
            continue
        w = len(found) + 0.5 * sum(1 for t in terms if t in nl) + 0.25 * sum(1 for t in terms if t in pl)
        scored.append((-w, rel, ln, name, doc))
    scored.sort()
    out = []
    for _, rel, ln, name, doc in scored[:n]:
        url = f"{FC_REPO}/blob/{FC_BRANCH}/{rel}#L{ln}"
        out.append(hit("fc", name, id=f"{rel}:{ln}", url=url, snippet=doc))
    return out


OAM_REPO = "https://github.com/openai/math"
OAM_BRANCH = "main"
OAM_MAX_MB = 200  # working tree (without .git)
OAM_TEXT = (".md", ".tex")
OAM_DATE = re.compile(r"^(.*?)-((?:January|February|March|April|May|June|July|August|September|October|November|December)"
                      r"-\d{1,2}-\d{4})$")
MONTHS = "January February March April May June July August September October November December".split()


def oam_dir():
    return os.path.join(ext_dir(), "openai-math")


def oam_sync():
    """Snapshot openai/math: md + tex only. First sync streams the ~1 GB tarball; later ones fetch only changed files."""
    return _snapshot_sync("oam", oam_dir(), "openai/math", oam_keep, OAM_MAX_MB, units_dir="preprints")


def _oam_files(root):
    for dp, dn, fns in os.walk(root):
        dn[:] = sorted(x for x in dn if not x.startswith("."))
        for fn in sorted(fns):
            if fn.endswith(OAM_TEXT):
                yield os.path.join(dp, fn)


def _oam_slug(slug):
    """'Some-Title-September-24-2026' -> ('Some Title', '2026-09-24'); no date -> (slug with spaces, '')."""
    m = OAM_DATE.match(slug)
    if not m:
        return slug.replace("-", " "), ""
    mon, day, yr = m.group(2).split("-")
    return m.group(1).replace("-", " "), f"{yr}-{MONTHS.index(mon) + 1:02d}-{int(day):02d}"


def _oam_unit(rel):
    """Grouping key and (title, date) for a repo-relative path: one unit per preprint folder."""
    parts = rel.split("/")
    if parts[0] == "preprints" and len(parts) > 2:
        t, dt = _oam_slug(parts[1])
        return "preprints/" + parts[1], t, dt
    return rel, rel, ""


LINK = re.compile(r"\[([^\]]+)\]\((preprints/([^/)]+)/[^)]*)\)")


def src_oam(q, n, o):
    root = oam_dir()
    if not os.path.isdir(root):
        raise Unavailable("oam: no local snapshot; run `./p lit sync --only oam` first (md/tex snapshot, ~150 MB, ~1 GB download)", "no-clone")
    autosync("oam", root)
    terms = terms_of(q)
    need = _need(terms)
    best = {}  # unit key -> (score, rel, ln, title, date, snippet)

    def offer(key, w, rel, ln, title, date, snip):
        if key not in best or w > best[key][0]:
            best[key] = (w, rel, ln, title, date, snip)
    for fp in _oam_files(root):
        try:
            text = pathlib.Path(fp).read_text(errors="replace")
        except OSError:
            continue
        low = text.lower()
        if not any(t in low for t in terms):
            continue
        rel = os.path.relpath(fp, root).replace(os.sep, "/")
        key, title, date = _oam_unit(rel)
        found = {t for t in terms if t in low}
        if rel in ("history.md", "CONTENTS.md"):  # index files: score per paragraph/line, name the manuscript
            for i, line in enumerate(text.splitlines(), 1):
                ll = line.lower()
                f = {t for t in terms if t in ll}
                if len(f) < need:
                    continue
                m = LINK.search(line)
                t2, d2 = (_oam_slug(m.group(3)) if m else (rel, ""))
                if m and m.group(1):
                    t2 = m.group(1) if len(m.group(1)) > 12 else t2
                snip = LINK.sub(lambda x: x.group(1), line).strip(" *-")
                offer(f"{rel}:{i}", len(f) + 0.1, rel, i, t2, d2, snip)
            continue
        if len(found) < need:
            continue
        ttl = ""
        if rel.endswith(".tex"):
            m = re.search(r"\\title(?:\[[^\]]*\])?\{((?:[^{}]|\{[^{}]*\})*)\}", text)
            ttl = re.sub(r"\\(?:[A-Za-z]+\*?|[()])\s*|[{}$]", "", m.group(1)) if m else ""
        else:
            m = re.search(r"^#+\s+(.+)$", text, re.M)
            ttl = m.group(1) if m else ""
        if key != rel:
            ttl = ttl if ttl and not rel.endswith("README.md") else title
        else:
            ttl = ttl or title
        w = len(found) + 0.5 * sum(1 for t in terms if t in ttl.lower()) \
            + min(0.4, 0.05 * sum(low.count(t) for t in terms)) + (0.1 if rel.endswith("README.md") else 0)
        ln, snip = 1, ""
        for i, line in enumerate(text.splitlines(), 1):
            ll = line.lower()
            if any(t in ll for t in terms):
                ln, snip = i, re.sub(r"\s+", " ", line).strip()[:300]
                break
        offer(key, w, rel, ln, _clean(ttl) or title, date, snip)
    out = []
    for w, rel, ln, title, date, snip in sorted(best.values(), key=lambda x: (-x[0], x[1]))[:n]:
        url = f"{OAM_REPO}/blob/{OAM_BRANCH}/{urllib.parse.quote(rel)}" + (f"#L{ln}" if rel.endswith(".md") else "")
        h = hit("oam", title, id=f"{rel}:{ln}", url=url, snippet=snip, year=date[:4] or None)
        h["date"] = date
        out.append(h)
    return out


FM_REPO = "https://github.com/anthropics/formal-math"
FM_BRANCH = "main"
FM_MAX_MB = 60  # md + tex working tree (the repo is ~32 MB, mostly Lean we do not keep)
FM_TEXT = (".md", ".tex")


def fm_dir():
    return os.path.join(ext_dir(), "formal-math")


def fm_keep(rel):
    """anthropics/formal-math: md + tex only (project READMEs and docs); never the Lean (6.5k files), pdf or json."""
    return rel.endswith(FM_TEXT) and not rel.startswith(".")


def fm_sync():
    """Snapshot anthropics/formal-math (~32 MB tarball, md/tex kept). Local only: full text is never published."""
    return _snapshot_sync("fm", fm_dir(), "anthropics/formal-math", fm_keep, FM_MAX_MB, units_dir=None)


def _fm_files(root):
    for dp, dn, fns in os.walk(root):
        dn[:] = sorted(x for x in dn if not x.startswith("."))
        for fn in sorted(fns):
            if fn.endswith(FM_TEXT):
                yield os.path.join(dp, fn)


def _fm_unit(rel):
    """Unit key and title for a repo-relative path: one unit per top-level project folder (vp-vnp, zeta23, ...)."""
    top = rel.split("/")[0]
    return (top, top) if "/" in rel else ("README.md", "formal-math")


def src_fm(q, n, o):
    root = fm_dir()
    if not os.path.isdir(root):
        raise Unavailable("fm: no local snapshot; run `./p lit sync --only fm` first (md/tex snapshot, small)", "no-clone")
    autosync("fm", root)
    terms = terms_of(q)
    need = _need(terms)
    best = {}
    for fp in _fm_files(root):
        try:
            text = pathlib.Path(fp).read_text(errors="replace")
        except OSError:
            continue
        low = text.lower()
        rel = os.path.relpath(fp, root).replace(os.sep, "/")
        key, title = _fm_unit(rel)
        found = {t for t in terms if t in low or t in rel.lower()}
        if len(found) < need:
            continue
        m = re.search(r"^#+\s+(.+)$", text, re.M)
        w = len(found) + 0.5 * sum(1 for t in terms if t in title.lower()) \
            + min(0.4, 0.05 * sum(low.count(t) for t in terms)) + (0.1 if rel.endswith("README.md") else 0)
        ln, snip = 1, m.group(1) if m else ""
        for i, line in enumerate(text.splitlines(), 1):
            if any(t in line.lower() for t in terms):
                ln, snip = i, re.sub(r"\s+", " ", line).strip()[:300]
                break
        if key not in best or w > best[key][0]:
            best[key] = (w, rel, ln, title + (f": {m.group(1)}" if m and key != rel else ""), snip)
    out = []
    for w, rel, ln, title, snip in sorted(best.values(), key=lambda x: (-x[0], x[1]))[:n]:
        out.append(hit("fm", title, id=f"{rel}:{ln}", url=f"{FM_REPO}/blob/{FM_BRANCH}/{urllib.parse.quote(rel)}#L{ln}", snippet=snip))
    return out


def _head_len(url):
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA}, method="HEAD")
        return int(_urlopen(req, 30)[1].get("Content-Length") or 0)
    except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError, ValueError):
        return 0


RES_PKG = re.compile(r'\{name:"((?:[^"\\]|\\.)*)",owner:"((?:[^"\\]|\\.)*)",fullName:"((?:[^"\\]|\\.)*)",'
                     r'(?:description:"((?:[^"\\]|\\.)*)",)?keywords:\[([^\]]*)\]')


def _js_str(s):
    try:
        return json.loads('"' + s + '"')
    except ValueError:
        return s


def reservoir_parse(js):
    """Slim package rows [fullName, description, [keywords], stars] from Reservoir's JS bundle text."""
    rows, seen = [], set()
    for m in RES_PKG.finditer(js):
        full = _js_str(m.group(3))
        if full in seen:
            continue
        seen.add(full)
        st = re.search(r"stars:(\d+)", js[m.end():m.end() + 800])
        rows.append([full, _js_str(m.group(4) or ""), re.findall(r'"((?:[^"\\]|\\.)*)"', m.group(5)),
                     int(st.group(1)) if st else 0])
    return rows


def _reservoir_index_path():
    return CACHE / "_reservoir_index.json"


def reservoir_index(load=True):
    """The slim index (7-day cache). load=False only reports whether a fresh one exists (no network)."""
    p = _reservoir_index_path()
    try:
        d = json.loads(p.read_text())
        if time.time() - d["t"] < TTL:
            return d["rows"]
    except (OSError, ValueError, KeyError):
        pass
    if not load:
        return None
    home = fetch(RESERVOIR + "/", headers={"Accept": "text/html"}, timeout=40).decode("utf-8", "replace")
    scripts = list(dict.fromkeys(re.findall(r'/_nuxt/[\w.\-]+\.js', home)))
    rows = None
    for sp in scripts:
        if _head_len(RESERVOIR + sp) < 5_000_000:
            continue
        rows = reservoir_parse(fetch(RESERVOIR + sp, headers={"Accept": "*/*"}, timeout=240, tries=2)
                               .decode("utf-8", "replace"))
        if rows:
            break
    if not rows:
        raise Unavailable("reservoir: package index not found in the site's JS (site changed?); "
                          "browse https://reservoir.lean-lang.org/packages?q=<query>", "site-changed")
    CACHE.mkdir(parents=True, exist_ok=True)
    tmp = str(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump({"t": time.time(), "rows": rows}, f)
    os.replace(tmp, p)
    return rows


def src_reservoir(q, n, o):
    if re.fullmatch(r"[\w.\-]+/[\w.\-]+", q.strip()):  # exact owner/name: small per-package API
        try:
            d = fetch_json(f"{RESERVOIR}/api/v1/packages/{q.strip()}")
        except urllib.error.HTTPError as e:
            if e.code != 404:
                raise
            e.close()
        else:
            return [hit("reservoir", d.get("fullName", q), id=d.get("fullName"),
                        url=f"{RESERVOIR}/@{d.get('owner')}/{d.get('name')}", year=(d.get("updatedAt") or "")[:4],
                        snippet=f"{d.get('description') or ''} | {d.get('stars', 0)} stars")]
    terms = terms_of(q)
    need = _need(terms)
    scored = []
    for full, desc, kws, stars in reservoir_index():
        nl, rest = full.lower(), (desc + " " + " ".join(kws)).lower()
        found = {t for t in terms if t in nl or t in rest}
        if len(found) < need:
            continue
        scored.append((-(len(found) + sum(1 for t in terms if t in nl)), -stars, full, desc, kws, stars))
    scored.sort()
    return [hit("reservoir", full, id=full, url=f"{RESERVOIR}/@{full}",
                snippet=f"{stars} stars | {desc}" + (f" [{', '.join(kws)}]" if kws else ""))
            for _, _, full, desc, kws, stars in scored[:n]]


# ---------------------------------------------------------------- ProofAtlas (sitemap index + page fetch)

PA = "https://proofatlas.ai"
PA_LABEL = "ProofAtlas (AI-produced, claims unrefereed)"
PA_PAGE_TEXT = 40_000  # chars of page text kept per cached page


def _pa_index_path():
    return CACHE / "_pa_index.json"


def _pa_title_of(url):
    seg = [x for x in urllib.parse.urlparse(url).path.split("/") if x]
    if not seg:
        return "ProofAtlas"
    return urllib.parse.unquote(seg[-1]).replace("-", " ").replace("_", " ").strip() or "ProofAtlas"


def pa_parse_sitemap(xml_bytes):
    """(page urls, nested sitemap urls) from sitemap XML. DOCTYPE/ENTITY declarations are refused."""
    if b"<!doctype" in xml_bytes[:4096].lower() or b"<!entity" in xml_bytes.lower():
        raise Unavailable("pa: sitemap contains a DOCTYPE/ENTITY declaration; refusing to parse", "site-changed")
    try:
        root = ET.fromstring(xml_bytes)
    except ET.ParseError as e:
        raise Unavailable(f"pa: sitemap is not valid XML ({e})", "site-changed")
    locs = [(el.text or "").strip() for el in root.iter() if el.tag.rsplit("}", 1)[-1] == "loc"]
    locs = [u for u in locs if u.startswith(("http://", "https://"))]
    if root.tag.rsplit("}", 1)[-1] == "sitemapindex":
        return [], locs
    return locs, []


def pa_sync():
    """Fetch sitemap.xml (and nested sitemaps, max 25) -> index rows [url, slug title]; cached."""
    todo, seen, urls = [PA + "/sitemap.xml"], set(), []
    while todo and len(seen) < 25:
        sm = todo.pop(0)
        if sm in seen:
            continue
        seen.add(sm)
        pages, nested = pa_parse_sitemap(fetch(sm, headers={"Accept": "application/xml,text/xml,*/*"},
                                               pace="proofatlas", timeout=40))
        urls.extend(pages)
        todo.extend(u for u in nested if urllib.parse.urlparse(u).netloc.endswith("proofatlas.ai"))
    urls = list(dict.fromkeys(urls))
    if not urls:
        raise Unavailable("pa: sitemap lists no pages (site changed?); browse https://www.proofatlas.ai/", "site-changed")
    rows = [[u, _pa_title_of(u)] for u in urls]
    CACHE.mkdir(parents=True, exist_ok=True)
    tmp = str(_pa_index_path()) + ".tmp"
    with open(tmp, "w") as f:
        json.dump({"t": time.time(), "rows": rows}, f)
    os.replace(tmp, _pa_index_path())
    return rows


def pa_index(load=True):
    """The index rows (7-day cache, auto re-synced when older). load=False: only a fresh cached one, no network."""
    try:
        d = json.loads(_pa_index_path().read_text())
        if time.time() - d["t"] < TTL:
            return d["rows"]
    except (OSError, ValueError, KeyError):
        pass
    return pa_sync() if load else None


class _PaPage(HTMLParser):
    """Collect <title>, meta description and visible text blocks. script/style/template/noscript/svg content is
    dropped, and so are nav/header/footer/aside elements and anything with a nav-like role or class/id token.
    Text inside <main>/<article> is kept separately and preferred when there is any."""
    SKIP = {"script", "style", "template", "noscript", "svg"}
    CHROME = {"nav", "header", "footer", "aside"}
    VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source",
            "track", "wbr"}
    BLOCK = {"p", "div", "li", "ul", "ol", "tr", "td", "th", "h1", "h2", "h3", "h4", "h5", "h6", "section",
             "pre", "blockquote", "table", "br", "dt", "dd", "article", "main"}
    ROLES = {"navigation", "banner", "contentinfo", "complementary", "search"}
    TOKENS = {"nav", "navbar", "navigation", "menu", "sidebar", "footer", "header", "breadcrumb", "breadcrumbs",
              "toolbar", "topbar", "skip"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.title, self.desc, self.all, self.main = "", "", [[]], [[]]
        self._in_title, self._stack = False, []  # stack of (tag, hides, is_main)

    def _hidden(self):
        return any(h for _, h, _ in self._stack)

    def _in_main(self):
        return any(m for _, _, m in self._stack)

    def _brk(self):
        for buf in (self.all, self.main):
            if buf[-1]:
                buf.append([])

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "meta":
            if (a.get("name") or a.get("property") or "").lower() in ("description", "og:description") \
                    and a.get("content") and not self.desc:
                self.desc = a["content"]
            return
        if tag in self.VOID:
            if tag == "br":
                self._brk()
            return
        toks = set(re.split(r"[\s_-]+", ((a.get("class") or "") + " " + (a.get("id") or "")).lower()))
        hides = (tag in self.SKIP or tag in self.CHROME or (a.get("role") or "").lower() in self.ROLES
                 or bool(toks & self.TOKENS) or "hidden" in a or a.get("aria-hidden") == "true")
        if tag == "title" and not self._hidden() and not self.title:
            self._in_title = True
        self._stack.append((tag, hides, tag in ("main", "article") or (a.get("role") or "").lower() == "main"))
        if tag in self.BLOCK:
            self._brk()

    def handle_endtag(self, tag):
        if tag == "title":
            self._in_title = False
        for i in range(len(self._stack) - 1, -1, -1):  # tolerate unclosed tags: pop to the matching open tag
            if self._stack[i][0] == tag:
                del self._stack[i:]
                break
        if tag in self.BLOCK:
            self._brk()

    def handle_data(self, data):
        if self._in_title:
            self.title += data
        elif data.strip() and not self._hidden():
            self.all[-1].append(data.strip())
            if self._in_main():
                self.main[-1].append(data.strip())


def _pa_blocks(buf):
    out = [" ".join(" ".join(b).split()) for b in buf]
    return [b for b in out if b]


def pa_parse_page(html_text):
    p = _PaPage()
    try:
        p.feed(html_text)
        p.close()
    except Exception:  # noqa: BLE001  malformed markup: keep what was parsed
        pass
    blocks = _pa_blocks(p.main) or _pa_blocks(p.all)
    out, tot = [], 0
    for b in blocks:  # cap the stored text
        if tot + len(b) > PA_PAGE_TEXT:
            break
        out.append(b)
        tot += len(b) + 1
    return {"title": " ".join(p.title.split()), "desc": " ".join(p.desc.split()), "blocks": out,
            "text": " ".join(out)}


def _pa_page_file(url):
    return CACHE / "_pa_pages" / (hashlib.sha1(url.encode()).hexdigest()[:20] + ".json")


def _pa_cached_page(url):
    """The fresh cached page for url (new format only), or None. No network."""
    try:
        d = json.loads(_pa_page_file(url).read_text())
        if time.time() - d["t"] < TTL and "blocks" in d["page"]:
            return d["page"]
    except (OSError, ValueError, KeyError):
        pass
    return None


def pa_page(url, refresh=False):
    """Parsed page (title, desc, blocks, text), cached 7 days per URL. Raises on network errors."""
    if not refresh:
        page = _pa_cached_page(url)
        if page is not None:
            return page
    raw = fetch(url, headers={"Accept": "text/html"}, pace="proofatlas", timeout=40, tries=2)
    page = pa_parse_page(raw[:3_000_000].decode("utf-8", "replace"))
    f = _pa_page_file(url)
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(json.dumps({"t": time.time(), "page": page}))
    return page


PA_BOILER_MIN_PAGES = 8


def pa_boilerplate(pages):
    """Blocks present in more than half of the pages (once there are enough pages to tell): site chrome."""
    if len(pages) < PA_BOILER_MIN_PAGES:
        return set()
    cnt = {}
    for p in pages:
        for b in set(p.get("blocks") or ()):
            cnt[b] = cnt.get(b, 0) + 1
    return {b for b, c in cnt.items() if c * 2 > len(pages)}


def pa_clean(page, boiler):
    """Page text with the repeated boilerplate blocks removed; the meta description when nothing is left."""
    blocks = [b for b in page.get("blocks") or () if b not in boiler]
    return blocks or ([page["desc"]] if page.get("desc") else [])


def pa_snippet(blocks, terms, width=200):
    """The sentence(s) around the best-matching terms, at most `width` chars."""
    if isinstance(blocks, str):
        blocks = [blocks]
    sents = [s for b in blocks for s in re.split(r"(?<=[.!?])\s+", b) if s]
    if not sents:
        return ""
    score = [sum(1 for t in terms if t in s.lower()) for s in sents]
    best = max(range(len(sents)), key=lambda i: (score[i], -i))
    if not terms or score[best] == 0:
        return sents[0][:width]
    s = sents[best]
    if len(s) > width:  # long sentence: window around the first matching term
        pos = min(s.lower().find(t) for t in terms if t in s.lower())
        i = max(0, pos - width // 3)
        return ("..." if i else "") + s[i:i + width]
    j = best + 1
    while j < len(sents) and len(s) + 1 + len(sents[j]) <= width:
        s += " " + sents[j]
        j += 1
    return s


def pa_crawl(limit=None, say=print):
    """Fetch every indexed page not yet fresh in the page cache (resumable; >= 1 s apart). Returns a stats dict."""
    rows = pa_index()
    t0, done, fail, fetched = time.time(), 0, 0, 0
    todo = [u for u, _ in rows if _pa_cached_page(u) is None]
    say(f"pa crawl: {len(rows)} indexed, {len(rows) - len(todo)} cached, {len(todo)} to fetch")
    for u in todo:
        if limit is not None and fetched >= limit:
            break
        try:
            pa_page(u, refresh=True)
            fetched += 1
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            fail += 1
            say(f"pa crawl: {u}: {type(e).__name__}")
        done += 1
        if done % 25 == 0:
            say(f"pa crawl: {done}/{len(todo)} ({fail} failed) {time.time() - t0:.0f}s")
    d = CACHE / "_pa_pages"
    size = sum(f.stat().st_size for f in d.glob("*.json")) if d.is_dir() else 0
    st = {"indexed": len(rows), "fetched": fetched, "failed": fail, "seconds": round(time.time() - t0, 1),
          "disk_mb": round(size / 1e6, 4)}
    say(f"pa crawl: done, fetched {fetched}, failed {fail}, {st['seconds']}s, page cache {st['disk_mb']} MB")
    return st


def _pa_tf(t, title, body):
    return (3 if t in title else 0) + min(body.count(t), 8) ** 0.5


def src_pa(q, n, o):
    terms = terms_of(q)
    need = _need(terms)
    rows = pa_index()
    pages = {u: _pa_cached_page(u) for u, _ in rows}
    boiler = pa_boilerplate([p for p in pages.values() if p])
    scored = []
    for url, title in rows:
        path = urllib.parse.urlparse(url).path.lower().replace("-", " ").replace("_", " ")
        pg = pages[url]
        if pg:
            ttl = (pg["title"] + " " + title + " " + path).lower()
            blocks = pa_clean(pg, boiler)
            body = (pg["desc"] + " " + " ".join(blocks)).lower()
            found = {t for t in terms if t in ttl or t in body}
            if len(found) < need:
                continue
            sc = sum(_pa_tf(t, ttl, body) for t in found)
        else:
            found = {t for t in terms if t in path or t in title.lower()}
            if len(found) < need:
                continue
            sc = 3.0 * len(found)
        scored.append((-len(found), -sc, len(url), url, title))
    scored.sort()
    out = []
    for *_, url, title in scored[:n]:
        try:
            page = pages[url] or pa_page(url)
            snip = pa_snippet(pa_clean(page, boiler), terms) or page["desc"]
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            page, snip = {"title": ""}, f"(page not fetched: {type(e).__name__})"
        h = hit("pa", page["title"] or title, url=url, snippet=snip, abstract=page.get("desc") or "")
        h["label"] = PA_LABEL
        out.append(h)
    return out


# ---------------------------------------------------------------- ccc (Collatz Conjecture Challenge: formalisation status per paper)

CCC = "https://ccchallenge.org"
CCC_LABEL = ("ccchallenge.org (status as listed there; 'audited' = status Formalised, i.e. human-audited by the "
             "challenge; other statuses are not)")
CCC_STATUS = {"formalised": "formalised", "ready to be audited": "audit", "being formalised": "in-progress"}
CCC_STATUS_TEXT = {"formalised": "formalised (audited)", "audit": "ready to be audited",
                   "in-progress": "being formalised", "none": "no formalisation listed", "unknown": "status unrecognised"}
CCC_STATUS_ARGS = ("formalised", "in-progress", "audit", "none")
CCC_CARD = re.compile(r'<div id="([^"]+)"\s+class="bg-white rounded-lg shadow-lg')
CCC_REPO_HOSTS = ("github.com", "gitlab.com", "codeberg.org", "bitbucket.org", "zenodo.org", "gitee.com")


def _ccc_index_path():
    return CACHE / "_ccc_index.json"


def ccc_parse(page):
    """Parse the ccchallenge.org index page (data only, never executed) -> rows. The /api and /htmx endpoints
    (formalisation records, proof assistant) are disallowed by robots.txt, so only what the page itself shows
    is indexed: key, title, authors, year, status, DOI/arXiv/URL, repo-like links, formalisation count."""
    page = page.decode("utf-8", "replace") if isinstance(page, bytes) else page
    marks = list(CCC_CARD.finditer(page))
    rows = []
    for i, m in enumerate(marks):
        card = page[m.end():marks[i + 1].start() if i + 1 < len(marks) else len(page)]
        t = re.search(r"<h3[^>]*>(.*?)</h3>", card, re.S)
        if not t:
            continue
        txt = lambda s: _clean(html.unescape(re.sub(r"<[^>]+>", " ", s)), 400)  # noqa: E731
        b = re.search(r"Formalisation Status Badge -->(.*?)</div>", card, re.S)
        badge = txt(b.group(1)).lower() if b else ""
        status = "none" if not badge else CCC_STATUS.get(badge, "unknown")
        au = re.search(r"Authors:</span>(.*?)</p>", card, re.S)
        authors = [a.strip() for a in re.split(r",\s*|\s+and\s+", txt(au.group(1))) if a.strip()] if au else []
        y = re.search(r'text-sm font-semibold text-gray-900">\s*(\d{4})\s*<', card)
        doi = arx = None
        urls, repos = [], []
        for u in re.findall(r'<a href="(https?://[^"]+)"', card):
            u = html.unescape(u)
            if re.match(r"https?://(dx\.)?doi\.org/", u):
                doi = doi or u
            elif "arxiv.org/abs/" in u:
                arx = arx or u
            elif urllib.parse.urlsplit(u).netloc.lower().removeprefix("www.") in CCC_REPO_HOSTS:
                repos.append(u)
            else:
                urls.append(u)
        fc = re.search(r"See formalisations(?:\s*\((\d+)\))?", card)
        rows.append({"key": m.group(1), "title": txt(t.group(1)), "authors": authors, "year": y.group(1) if y else None,
                     "status": status, "doi": doi, "arxiv": arx, "url": urls[0] if urls else None,
                     "repos": repos, "formalisations": int(fc.group(1) or 0) if fc else 0})
    if not rows:
        raise Unavailable("ccc: no paper cards found on the index page (site changed?); browse https://ccchallenge.org/",
                          "site-changed")
    return rows


def ccc_sync():
    """Fetch the one index page (robots.txt allows it) and cache the parsed rows 7 days."""
    rows = ccc_parse(fetch(CCC + "/", headers={"Accept": "text/html"}, pace="ccchallenge", timeout=60))
    CACHE.mkdir(parents=True, exist_ok=True)
    tmp = str(_ccc_index_path()) + ".tmp"
    with open(tmp, "w") as f:
        json.dump({"t": time.time(), "rows": rows}, f)
    os.replace(tmp, _ccc_index_path())
    return rows


def ccc_index(load=True):
    """Rows (7-day cache, re-synced when older). load=False: only a fresh cached copy, no network."""
    try:
        d = json.loads(_ccc_index_path().read_text())
        if time.time() - d["t"] < TTL:
            return d["rows"]
    except (OSError, ValueError, KeyError):
        pass
    return ccc_sync() if load else None


def src_ccc(q, n, o):
    st = o.get("status")
    if st and st not in CCC_STATUS_ARGS:
        raise Unavailable(f"ccc: --status must be one of {', '.join(CCC_STATUS_ARGS)}", "other")
    terms = terms_of(q) if q.strip() else []
    need = _need(terms) if terms else 0
    scored = []
    for r in ccc_index():
        if st and r["status"] != st:
            continue
        ttl = r["title"].lower()
        meta = " ".join(r["authors"] + [r["key"], str(r["year"] or "")]).lower()
        found = {t for t in terms if t in ttl or t in meta}
        if len(found) < need:
            continue
        sc = sum((2 if t in ttl else 0) + (1 if t in meta else 0) for t in found)
        scored.append((-len(found), -sc, r["year"] or "9999", r["key"], r))
    scored.sort(key=lambda x: x[:4])
    out = []
    for *_, r in scored[:n]:
        h = hit("ccc", r["title"], year=r["year"], authors=r["authors"], id=f"ccc:{r['key']}",
                url=r["repos"][0] if r["repos"] else f"{CCC}/#{r['key']}", doi=r["doi"], arxiv=r["arxiv"])
        h.update(label=CCC_LABEL, status=r["status"], audited=r["status"] == "formalised", key=r["key"],
                 repos=r["repos"], formalisations=r["formalisations"], site=f"{CCC}/#{r['key']}")
        out.append(h)
    return out


def _ccc_tail(h):
    st = CCC_STATUS_TEXT.get(h.get("status"), h.get("status") or "?")
    n = h.get("formalisations") or 0
    extra = f" [{n} formalisation record{'s' if n != 1 else ''} on site]" if n and not h.get("repos") else ""
    link = (h.get("repos") or [h.get("site") or h.get("url") or ""])[0].removeprefix("https://")
    return f"{st}{extra} {link}"


def ccc_fmt(h, width=100):
    return (f"[ccc] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} \u2014 "
            + _ccc_tail(h))


# ---------------------------------------------------------------- md (mathdiscoveries.org: AI-generated Lean-backed results)

MD = "https://mathdiscoveries.org"
MD_LABEL = "mathdiscoveries.org (AI-generated, Lean-backed, UNREFEREED; Tyler B. Hughes' gallery; status as the site states it)"
MD_AUTHOR = "Tyler B. Hughes"
MD_UA = {"User-Agent": "principia-cli", "Accept": "text/html"}
MD_REFRESH = 12 * 3600  # re-sync the index when older than this
MD_STATEMENT = 600  # chars of statement kept per record
MD_PAL = re.compile(r"PALOMAR-\d{4}-\d\d-\d\d-\d+")


def _md_dir():
    return CACHE / "md"


def _md_index_path():
    return _md_dir() / "index.json"


class _MdPage(HTMLParser):
    """One /results/<slug> page: meta tags, h1, status badges (text + title), breadcrumb, facts <dt>/<dd>,
    per-<h2> section text, all hrefs. KaTeX renderings are replaced by their TeX annotation; script/style dropped."""
    SKIP = {"script", "style", "template", "noscript", "svg"}
    VOID = _PaPage.VOID
    BLOCK = _PaPage.BLOCK

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta, self.hrefs, self.badges, self.badge_titles, self.crumbs = {}, [], [], [], []
        self.facts, self.sections, self.times = {}, {}, []
        self.h1 = ""
        self.stack, self.cap, self.buf = [], {}, {}
        self.sec = None
        self.math = 0
        self.skip = 0
        self.dt = None

    def _begin(self, name, key=None):
        self.cap[name] = self.cap.get(name, 0) + 1
        self.buf.setdefault(name, []).append("")
        return name

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        cls = (a.get("class") or "").split()
        if tag == "meta" and (a.get("name") or a.get("property")):
            k, v = a.get("name") or a.get("property"), a.get("content") or ""
            self.meta.setdefault(k, []).append(v)
        if tag == "a" and a.get("href"):
            self.hrefs.append(a["href"])
        if tag == "time" and a.get("datetime"):
            self.times.append(a["datetime"])
        if tag in self.VOID:
            return
        caps = []
        if tag in self.SKIP or "katex-html" in cls:
            self.skip += 1
            caps.append(("skip", None))
        elif tag == "math":
            self.math += 1
            caps.append(("math", None))
        elif self.math and tag == "annotation":
            caps.append(("ann", self._begin("ann")))
        if tag == "h1":
            caps.append(("cap", self._begin("h1")))
        if tag in ("a", "span") and "badge" in cls:
            self.badge_titles.append(_clean(a.get("title") or ""))
            caps.append(("cap", self._begin("badge")))
        if tag == "nav" and "crumb" in cls:
            caps.append(("crumbnav", None))
            self.cap["crumbnav"] = self.cap.get("crumbnav", 0) + 1
        if tag == "a" and self.cap.get("crumbnav"):
            caps.append(("cap", self._begin("crumb")))
        if tag in ("dt", "dd"):
            caps.append(("cap", self._begin(tag)))
        if tag == "h2":
            self.sec = a.get("id") or "-"
            caps.append(("h2", None))
            self.cap["h2"] = self.cap.get("h2", 0) + 1
        self.stack.append((tag, caps))
        if tag in self.BLOCK:
            self._data(" ")

    def handle_endtag(self, tag):
        if tag in self.BLOCK:
            self._data(" ")
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i][0] == tag:
                for t, caps in reversed(self.stack[i:]):
                    for kind, name in reversed(caps):
                        self._end(kind, name)
                del self.stack[i:]
                return

    def _end(self, kind, name):
        if kind == "skip":
            self.skip -= 1
        elif kind == "math":
            self.math -= 1
            self._data(" ", force=True)
        elif kind == "crumbnav":
            self.cap["crumbnav"] -= 1
        elif kind == "h2":
            self.cap["h2"] -= 1
        elif kind in ("cap", "ann"):
            self.cap[name] -= 1
            text = " ".join("".join(self.buf[name].pop()).split())
            if kind == "ann":
                return
            if name == "h1":
                self.h1 = self.h1 or text
            elif name == "badge" and text:
                self.badges.append(text)
            elif name == "crumb" and text:
                self.crumbs.append(text)
            elif name == "dt":
                self.dt = text
            elif name == "dd" and self.dt:
                self.facts.setdefault(self.dt, text)

    def _data(self, s, force=False):
        if self.skip and not force:
            return
        if self.math and not self.cap.get("ann"):
            return
        for name in ("h1", "badge", "crumb", "dt", "dd", "ann"):
            if self.cap.get(name) and self.buf.get(name):
                for i in range(len(self.buf[name])):
                    self.buf[name][i] += s
        if self.sec and not self.cap.get("h2"):
            cur = self.sections.get(self.sec, "")
            if len(cur) < 3000:
                self.sections[self.sec] = cur + s

    def handle_data(self, data):
        self._data(" " + data + " " if self.cap.get("ann") else data)


def _md_page_url(base, href):
    u = urllib.parse.urljoin(base, html.unescape(href)).split("#")[0]
    return re.sub(r"\.html$", "", u)


def md_parse_page(raw, slug, now=None):
    """Parse one result page (HTML, untrusted, never executed) -> index record. Every field degrades to
    empty/None when the page does not have it."""
    text = raw.decode("utf-8", "replace") if isinstance(raw, bytes) else raw
    p = _MdPage()
    try:
        p.feed(text)
        p.close()
    except Exception:  # noqa: BLE001  malformed markup: keep what was parsed
        pass
    url = f"{MD}/results/{slug}"
    m1 = lambda k: next((v for v in p.meta.get(k, []) if v), "")  # noqa: E731
    title = _clean(p.h1 or m1("citation_title") or re.sub(r"\s*[·|-]\s*Math Discoveries\s*$", "",
                   (re.search(r"<title>(.*?)</title>", text, re.S) or [0, ""])[1])) or slug
    desc = _clean(m1("description") or m1("og:description"))
    sec = p.sections.get("the-statement") or next((v for k, v in p.sections.items() if v.strip()), "")
    statement = re.sub(r" ([.,;:!?)\]])", r"\1", re.sub(r"([(\[]) ", r"\1", " ".join(sec.split())))
    if len(statement) < 40:
        statement = desc or statement
    statement = preview(statement, MD_STATEMENT)
    date = (m1("citation_publication_date") or (p.times[-1] if p.times else "")).replace("/", "-")[:10]
    hrefs = [_md_page_url(url, h) for h in p.hrefs if not h.startswith(("#", "javascript:", "mailto:"))]
    low = lambda s: s.lower()  # noqa: E731
    repo = next((h for h in hrefs if re.match(r"https://github\.com/mathdiscoveries/[^/?#]+$", h)), None)
    pdfs = [h for h in hrefs if "/static/papers/" in h and h.endswith(".pdf")]
    pdf = m1("citation_pdf_url") or next((h for h in pdfs if not h.endswith(("-ams.pdf", "-dossier.pdf"))), None) \
        or (pdfs[0] if pdfs else None)
    doi = list(dict.fromkeys(re.findall(r"doi\.org/(10\.5281/zenodo\.\d+)", " ".join(hrefs))))  # own preprint(s), not the references
    if m1("citation_doi") and m1("citation_doi") not in doi:
        doi.insert(0, m1("citation_doi"))
    pal = MD_PAL.findall(" ".join(hrefs) + " " + p.facts.get("Registry", ""))
    blue = next((h for h in hrefs if "/blueprints/" in h and not h.endswith("/blueprints")), None)
    walk = next((h for h in hrefs if "/walkthroughs/" in h and not h.endswith("/walkthroughs")), None)
    ev = " ".join(p.badge_titles + list(p.facts.values())).lower()
    badges = [b for b in dict.fromkeys(p.badges) if b and b not in ("Preprint DOI", "Unrefereed")]
    tags = [c for c in p.crumbs if low(c) not in ("research", "home")]
    return {"slug": slug, "url": url, "title": title, "statement": statement,
            "status": badges, "kind": p.facts.get("Kind", ""), "status_text": preview(p.facts.get("Status", ""), 300),
            "tags": tags, "date": date, "authors": m1("citation_author") and p.meta["citation_author"] or [MD_AUTHOR],
            "repo": repo, "pdf": pdf, "doi": doi, "palomar": pal[0] if pal else None,
            "blueprint": blue, "walkthrough": walk,
            "sorry_free": True if re.search(r"zero sorry|sorry-free|no sorry|0 sorry", ev) else None,
            "native_decide_free": True if re.search(r"zero native_decide|native_decide-free|no native_decide", ev) else None,
            "t": now if now is not None else time.time()}


def md_parse_sitemap(xml_bytes):
    """{kind: [slug, ...]} for /results/, /blueprints/, /walkthroughs/ entries of the sitemap."""
    pages, _ = pa_parse_sitemap(xml_bytes)
    out = {"results": [], "blueprints": [], "walkthroughs": []}
    for u in pages:
        seg = [x for x in urllib.parse.urlparse(u).path.split("/") if x]
        if len(seg) == 2 and seg[0] in out:
            out[seg[0]].append(urllib.parse.unquote(seg[1]))
    return out


def md_load():
    try:
        d = json.loads(_md_index_path().read_text())
        if isinstance(d.get("records"), dict):
            return d
    except (OSError, ValueError, AttributeError):
        pass
    return None


def _md_save(d):
    _md_dir().mkdir(parents=True, exist_ok=True)
    tmp = str(_md_index_path()) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f)
    os.replace(tmp, _md_index_path())


def md_sync(refresh_all=False, limit=None, say=lambda m: None):
    """Incremental: sitemap, then each /results/<slug> that is new or older than 7 days (all with refresh_all),
    >= 0.5 s apart. The sitemap carries no <lastmod>, so page age stands in for it. Saves as it goes (resumable).
    Returns (records, stats)."""
    sm = md_parse_sitemap(fetch(MD + "/sitemap.xml", headers=MD_UA, pace="mathdiscoveries", timeout=40))
    if not sm["results"]:
        raise Unavailable("md: sitemap lists no /results/ pages (site changed?); browse https://mathdiscoveries.org/",
                          "site-changed")
    d = md_load() or {"records": {}}
    recs = {s: r for s, r in d["records"].items() if s in set(sm["results"])}  # drop results the site removed
    now = time.time()
    todo = [s for s in sm["results"] if refresh_all or s not in recs or now - recs[s].get("t", 0) > TTL]
    say(f"md: {len(sm['results'])} results listed, {len(todo)} to fetch")
    fetched = failed = 0
    for s in todo:
        if limit is not None and fetched >= limit:
            break
        try:
            raw = fetch(f"{MD}/results/{urllib.parse.quote(s)}", headers=MD_UA, pace="mathdiscoveries",
                        timeout=40, tries=2)
            recs[s] = md_parse_page(raw[:3_000_000], s)
            fetched += 1
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            failed += 1
            say(f"md: {s}: {type(e).__name__}")
        if (fetched + failed) % 20 == 0:
            _md_save({"t": d.get("t", 0), "records": recs})
    for s, r in recs.items():  # the sitemap lists blueprint/walkthrough pages even when a result page does not link them
        if not r.get("blueprint") and s in sm["blueprints"]:
            r["blueprint"] = f"{MD}/blueprints/{s}"
        if not r.get("walkthrough") and s in sm["walkthroughs"]:
            r["walkthrough"] = f"{MD}/walkthroughs/{s}"
    d = {"t": time.time() if not failed or fetched or not d.get("t") else d["t"], "records": recs}
    _md_save(d)
    return recs, {"listed": len(sm["results"]), "fetched": fetched, "failed": failed}


def md_index(load=True):
    """Records as a list. load=False: whatever is cached (any age), no network. Otherwise re-syncs when the cache
    is older than 12 h (or missing); if that fails and an old index exists, the old one is used."""
    d = md_load()
    if d and (not load or time.time() - d.get("t", 0) < MD_REFRESH):
        return list(d["records"].values())
    if not load:
        return None
    try:
        return list(md_sync()[0].values())
    except (Unavailable, urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError):
        if d:
            return list(d["records"].values())
        raise


def src_md(q, n, o):
    st, tag = (o.get("status") or "").lower(), (o.get("tag") or "").lower()
    terms = terms_of(q) if q.strip() else []
    need = _need(terms) if terms else 0
    scored = []
    for r in md_index():
        stat = " ".join(r["status"] + [r.get("kind") or "", r.get("status_text") or ""]).lower()
        tags = " ".join(r["tags"]).lower()
        if st and st not in stat:
            continue
        if tag and tag not in tags:
            continue
        ttl = (r["title"] + " " + r["slug"].replace("-", " ")).lower()
        body = (r["statement"] + " " + tags + " " + stat).lower()
        found = {t for t in terms if t in ttl or t in body}
        if len(found) < need:
            continue
        sc = sum((3 if t in ttl else 0) + (1 if t in tags else 0) + min(body.count(t), 5) ** 0.5 for t in found)
        scored.append((-len(found), -sc, r["date"] or "", r["slug"], r))
    scored.sort(key=lambda x: x[:4])
    out = []
    for *_, r in scored[:n]:
        h = hit("md", r["title"], year=(r.get("date") or "")[:4] or None, authors=["Hughes"], id=f"md:{r['slug']}",
                url=r["url"], doi=(r.get("doi") or [None])[0], snippet=r["statement"], abstract=r["statement"])
        h.update(label=MD_LABEL, date=r.get("date"), status=r["status"], tags=r["tags"], repo=r.get("repo"),
                 pdf=r.get("pdf"), palomar_id=r.get("palomar"), blueprint=r.get("blueprint"),
                 walkthrough=r.get("walkthrough"), sorry_free=r.get("sorry_free"),
                 native_decide_free=r.get("native_decide_free"), kind=r.get("kind"), md_url=r["url"],
                 md_status="; ".join(x[:60] for x in r["status"][:2]))
        out.append(h)
    return out


def src_atlas(q, n, o):
    from principia import atlas
    return atlas.search(q, n, o)


def md_fmt(h, snip=110):
    s = (h.get("snippet") or "")[:snip]
    bits = [h.get("md_status") or "no status badge", "AI-generated, unrefereed"]
    if h.get("sorry_free"):
        bits.append("page: sorry-free" + (", native_decide-free" if h.get("native_decide_free") else ""))
    if h.get("palomar_id"):
        bits.append(h["palomar_id"])
    return (f"[md] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:100]} | "
            + "; ".join(bits) + (f" | {s}" if s else "") + f"  {h.get('url') or ''}")


# ---------------------------------------------------------------- sc: solved-conjectures (AI-curated catalogue)

SC_REPO = "1337isnot1337/solved-conjectures"
SC_RAW = f"https://raw.githubusercontent.com/{SC_REPO}/main"
SC_SITE = "https://itsdavis.com/solved-conjectures"
SC_GH = f"https://github.com/{SC_REPO}"
SC_LABEL = ("solved-conjectures (math drop curated by OpenAI Codex and Cinna Davis; AI-curated, UNREFEREED; "
            "status and Lean column as the catalogue states them)")
SC_REFRESH = 12 * 3600
SC_STATEMENT = 600
_SC_LINK = re.compile(r"\[([^\]]+)\]\(([^)\s]+)\)")
_SC_SLUG = re.compile(r"(?:results|docs)/([\w.\-]+)")
_SC_NAME = re.compile(r"^[\w.\-]+$")


def _sc_dir():
    return CACHE / "sc"


def _sc_abs(u):
    """Repo-relative link -> absolute GitHub URL."""
    if re.match(r"^[a-z]+://", u):
        return u
    return f"{SC_GH}/tree/main/{u.lstrip('./')}"


def _sc_plain(t):
    t = _SC_LINK.sub(r"\1", t).replace("$`", "$").replace("`$", "$").replace("**", "")
    return re.sub(r"\s+", " ", t).strip()


def _sc_lean(cell):
    c = cell.lower()
    if "not formalized" in c or "not formalised" in c or "\u2b1c" in c:
        return "no Lean"
    if "partial" in c or "\u25d0" in c:
        return "Lean partial"
    if "complete" in c or "\u2611" in c or "\u2705" in c or "lean" in c:
        return "Lean complete" if "complete" in c or "\u2611" in c or "\u2705" in c else "Lean"
    return _sc_plain(cell)[:40]


def _sc_verdict(section, title, statement):
    s = section.lower()
    if "partial" in s or "(partial)" in title.lower():
        return "partial"
    if "consequence" in s:
        return "consequence"
    if "supplement" in s:
        return "supplement"
    return "solved"


def sc_parse(text):
    """CONTENTS.md -> {key: record}. Entries are table rows (Result | Scope | Lean status | Evidence, or the
    Problem/Result/Formalization variant) and `- **Title.** text` bullets, under `## area` headings."""
    recs, area = {}, ""
    for line in text.splitlines():
        line = line.rstrip()
        if line.startswith("## "):
            area = _sc_plain(line[3:])
            continue
        title = stmt = lean = ""
        if line.startswith("|") and not line.startswith("| ---"):
            cells = [c.strip() for c in re.split(r"(?<!\\)\s\|\s", line.strip().strip("|").strip())]
            if len(cells) < 3:
                continue
            first = _SC_LINK.search(cells[0])
            if not first or cells[0] in ("Result", "Problem", "Consequence"):
                continue
            title = _sc_plain(cells[0])
            stmt = _sc_plain(" | ".join(cells[1:-2] if len(cells) > 3 else cells[1:2]))
            lean = _sc_lean(cells[-2]) if len(cells) > 3 else ""
        elif line.startswith("- **"):
            m = re.match(r"- \*\*(.+?)\.?\*\*\s*(.*)", line)
            if not m:
                continue
            title, stmt = _sc_plain(m.group(1)).rstrip("."), _sc_plain(m.group(2))
        else:
            continue
        links = [(_sc_plain(t), _sc_abs(u)) for t, u in _SC_LINK.findall(line)]
        m = _SC_SLUG.search(line)
        slug = m.group(1) if m else "x-" + hashlib.sha1(title.encode()).hexdigest()[:8]
        key, i = slug, 1
        while key in recs:
            i += 1
            key = f"{slug}~{i}"
        kind = "docs" if m and "docs/" + slug in line and "results/" + slug not in line else "results"
        url = f"{SC_SITE}/{kind}/{slug}/" if m else (links[0][1] if links else SC_SITE + "/")
        verdict = _sc_verdict(area, title, stmt)
        recs[key] = {"slug": key, "title": title, "area": area, "verdict": verdict, "lean": lean,
                     "status": verdict + ("; " + lean if lean else ""),
                     "statement": preview(stmt, SC_STATEMENT), "url": url,
                     "repo_url": f"{SC_GH}/tree/main/{kind}/{slug}" if m else None,
                     "links": links[:8], "lean_files": [u for t, u in links if ".lean" in u or "/lean/" in u][:3]}
    return recs


def sc_load():
    try:
        d = json.loads((_sc_dir() / "index.json").read_text())
        return d if isinstance(d, dict) and isinstance(d.get("records"), dict) else None
    except (OSError, ValueError):
        return None


def sc_sync(force=False, say=lambda m: None):
    """One conditional GET of CONTENTS.md (ETag = content hash: unchanged means no download, no re-parse).
    Returns (records, changed)."""
    d = sc_load()
    h = {"User-Agent": UA, "Accept-Encoding": "gzip"}
    if d and d.get("etag") and not force:
        h["If-None-Match"] = d["etag"]
    _pace("sc")
    req = urllib.request.Request(SC_RAW + "/CONTENTS.md", headers=h)
    try:
        _, hdrs, raw = _urlopen(req, 40)
    except urllib.error.HTTPError as e:
        if e.code == 304 and d:
            e.close()
            d["t"] = time.time()
            _sc_save(d)
            say("sc: unchanged (304)")
            return d["records"], False
        raise
    recs = sc_parse(raw.decode("utf-8", "replace"))
    if not recs:
        raise Unavailable("sc: CONTENTS.md lists no entries (format changed?); browse " + SC_SITE + "/", "site-changed")
    _sc_save({"t": time.time(), "etag": (hdrs or {}).get("ETag") or "", "records": recs})
    say(f"sc: indexed {len(recs)} entries")
    return recs, True


def _sc_save(d):
    _sc_dir().mkdir(parents=True, exist_ok=True)
    tmp = str(_sc_dir() / "index.json") + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f)
    os.replace(tmp, _sc_dir() / "index.json")


def sc_index(load=True):
    """Records as a list. load=False: whatever is cached, no network. Otherwise a conditional re-sync when the
    cache is older than 12 h (or missing); on failure an old index is used."""
    d = sc_load()
    if d and (not load or time.time() - d.get("t", 0) < SC_REFRESH):
        return list(d["records"].values())
    if not load:
        return None
    try:
        return list(sc_sync()[0].values())
    except (Unavailable, urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError):
        if d:
            return list(d["records"].values())
        raise


def src_sc(q, n, o):
    st = (o.get("status") or "").lower()
    terms = terms_of(q) if q.strip() else []
    need = _need(terms) if terms else 0
    scored = []
    for r in sc_index():
        stat = (r["status"] + " " + r.get("lean", "")).lower()
        if st and st not in stat:
            continue
        ttl = (r["title"] + " " + r["slug"].replace("-", " ")).lower()
        body = (r["statement"] + " " + r["area"] + " " + stat).lower()
        found = {t for t in terms if t in ttl or t in body}
        if len(found) < need:
            continue
        sc = sum((3 if t in ttl else 0) + (1 if t in r["area"].lower() else 0) + min(body.count(t), 5) ** 0.5
                 for t in found)
        scored.append((-len(found), -sc, r["slug"], r))
    scored.sort(key=lambda x: x[:3])
    out = []
    for *_, r in scored[:n]:
        h = hit("sc", r["title"], id=f"sc:{r['slug']}", url=r["url"], snippet=r["statement"],
                abstract=r["statement"])
        h.update(label=SC_LABEL, status=r["status"], area=r["area"], repo=r.get("repo_url"),
                 lean_files=r.get("lean_files"), links=r.get("links"))
        out.append(h)
    return out


def sc_fmt(h, snip=110):
    s = (h.get("snippet") or "")[:snip]
    return (f"[sc] {h['title'][:100]} | {h.get('status') or '?'} | {h.get('area') or ''} | AI-curated, unrefereed"
            + (f" | {s}" if s else "") + f"  {h.get('url') or ''}")


def sc_show(slug, refresh=False, maxc=6000):
    """The README of one result (raw file from the repo), cached 7 days; falls back to PROOF.md."""
    base = slug.split("~")[0]
    if not _SC_NAME.match(base):
        raise Unavailable(f"sc: bad slug {slug!r}")
    f = _sc_dir() / "show" / f"{base}.md"
    if f.exists() and not refresh and time.time() - f.stat().st_mtime < TTL:
        return f.read_text()[:maxc]
    last = None
    for name in ("README.md", "PROOF.md", "proof.md"):
        try:
            _pace("sc")
            body = fetch(f"{SC_RAW}/results/{base}/{name}", headers={"Accept": "text/plain"}).decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            last = e
            if e.code == 404:
                e.close()
                continue
            raise
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(body)
        return body[:maxc]
    raise Unavailable(f"sc: no README.md/PROOF.md for results/{base} ({last})", "other")


# ---------------------------------------------------------------- aac: Alpoge-Anonymous-Claude Lean results
AAC_LABEL = ("aac (Alpoge-Anonymous-Claude Lean results, verified by Sutherland; statements Lean-checked with standard "
             "axioms, but whether they match the intended mathematics is not settled; readable-edition names have "
             "collision bugs, e.g. LogRadicalBoundAbove is a lower bound: prefer the published statement names)")
AAC_CARDS = paths.ROOT / "work" / "corpus" / "aac_cards.jsonl"


def _aac_dir():
    return CACHE / "aac"


def _aac_get(name, url):
    """Fetch (paced) into the cache dir, return bytes. Untrusted data: parsed only."""
    _pace("aac")
    b = fetch(url)
    _aac_dir().mkdir(parents=True, exist_ok=True)
    (_aac_dir() / name).write_bytes(b)
    return b


def aac_sync(say=lambda m: None):
    """Fetch the verification pages + explorer data into CACHE/aac, rebuild work/corpus/aac_cards.jsonl."""
    from principia import aac
    S = aac.SITE
    main = _aac_get("main.html", S + "/index.html").decode("utf-8", "replace")
    further = _aac_get("further.html", S + "/further/index.html").decode("utf-8", "replace")
    bridges = _aac_get("bridges.html", S + "/bridges/index.html").decode("utf-8", "replace")
    stmts, projects = aac.parse_main(main)
    fr = aac.parse_further(further)
    br = aac.parse_bridges(bridges)
    atlas = aac.gunzip_json(_aac_get("atlas.json.gz", S + "/explorer/data/atlas.json.gz"))
    names = aac.gunzip_json(_aac_get("names.json.gz", S + "/explorer/data/names.json.gz"))
    graph = aac.gunzip_json(_aac_get("graph-zp.json.gz", f"{S}/explorer/data/views/{aac.STRUCT_VIEW}/graph.json.gz"))
    structs = aac.rank_structures(graph, atlas, names=names.get("d"))
    cards = aac.build_cards(stmts, fr, br, structs, projects)
    if not stmts or not fr:
        raise Unavailable("aac: pages parsed to no statements/further theorems (format changed?)", "site-changed")
    aac.write_cards(cards, AAC_CARDS)
    say(f"aac: {len(cards)} cards -> {AAC_CARDS}")
    return cards


def src_aac(q, n, o):
    from principia import aac
    cards = aac.read_cards(AAC_CARDS)
    if not cards:
        raise Unavailable("aac: no cards file (work/corpus/aac_cards.jsonl); run lit aac --sync", "not-cached")
    terms = terms_of(q) if q.strip() else []
    kind = (o.get("status") or "").lower() or None  # --status statement|further|structure|bridge
    found = aac.search_cards(cards, terms, _need(terms) if terms else 0, kind, n)
    out = []
    for c in found:
        links = c.get("links") or {}
        url = links.get("explorer") or links.get("page") or links.get("file") or aac.SITE + "/index.html"
        h = hit("aac", c["name"], id=c["id"], url=url, snippet=c["statement"], abstract=c["statement"])
        h.update(label=AAC_LABEL, kind=c["kind"], project=c.get("project"), tags=c.get("tags"), fields=c.get("fields"),
                 links=links, note=c.get("note"))
        out.append(h)
    return out


# ---------------------------------------------------------------- stacks: Stacks Project tags + AxiomMath Lean formalization
STACKS_LABEL = ("Stacks Project (de Jong et al., GFDL) with AxiomMath Lean formalization; Core = human-reviewed, "
                "Frontier = AI-written, unreviewed")
STACKS_CARDS = paths.ROOT / "work" / "corpus" / "stacks_cards.jsonl"
STACKS_NEW = paths.ROOT / "work" / "corpus" / "stacks_new.md"
STACKS_META = STACKS_CARDS.with_suffix(".meta.json")  # commit shas of the two repos at the last sync (links are built at print time)


def stacks_meta():
    try:
        return json.loads(STACKS_META.read_text())
    except (OSError, ValueError):
        return {}


def _stacks_dir():
    return CACHE / "stacks"


def _stacks_stream(url, handle, say):
    """Stream a codeload tarball (untrusted data: members only parsed, never extracted to disk)."""
    from principia import stacks
    _pace("codeload.github.com")
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with _OPENER.open(req, timeout=120) as resp:
        return stacks.stream_tar(resp, handle)


def _stacks_history(say):
    """Per-file git history from a blobless clone (commits and trees only), deleted afterwards. {} when git/network fail."""
    from principia import stacks
    import tempfile
    tmp = tempfile.mkdtemp(prefix="stacks_hist_", dir=str(_stacks_dir()))
    try:
        r = subprocess.run(["git", "clone", "--filter=blob:none", "--no-checkout", "-q", stacks.AX_REPO + ".git", tmp + "/h"],
                           capture_output=True, text=True, timeout=300)
        if r.returncode:
            say("stacks: history clone failed (" + r.stderr.strip()[:100] + "); no per-file dates")
            return {}
        log = subprocess.run(["git", "-C", tmp + "/h", "log", "--reverse", "--name-status", "-M100%", "--format=C\t%h\t%aI\t%an",
                              "--", "StacksCore", "StacksFrontier"], capture_output=True, text=True, timeout=300).stdout
        return stacks.parse_history(log)
    except (OSError, subprocess.SubprocessError) as e:
        say(f"stacks: history unavailable ({e})")
        return {}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def stacks_sync(say=lambda m: None):
    """Stream the Stacks tex + the Lean repo, join per tag, rewrite cards, print/write what's new since the last sync."""
    from principia import stacks
    d = _stacks_dir()
    d.mkdir(parents=True, exist_ok=True)
    texts = {}

    def on_sp(path, b):
        if path == "tags/tags" or (path.endswith(".tex") and "/" not in path):
            texts[path] = b.decode("utf-8", "replace")  # noqa: F821
    sp_sha = _stacks_stream("https://codeload.github.com/stacks/stacks-project/tar.gz/HEAD", on_sp, say)
    chapters = [p[:-4] for p in texts if p.endswith(".tex")]
    tags = stacks.parse_tags(texts.get("tags/tags", ""), chapters)
    if len(tags) < 1000:
        raise Unavailable("stacks: tags/tags parsed to almost nothing (format changed?)", "site-changed")
    tex = {c: stacks.parse_tex(texts[c + ".tex"]) for c in chapters}
    del texts
    say(f"stacks: {len(tags)} tags, {sum(len(v) for v in tex.values())} labelled items from the tex source")
    lean = []

    def on_ax(path, b):
        if path.endswith(".lean") and path.startswith(("StacksCore/", "StacksFrontier/")) and b"stacks" in b:
            lean.extend(stacks.extract_decls(b.decode("utf-8", "replace"), path))
    sha = _stacks_stream("https://codeload.github.com/AxiomMath/Stacks/tar.gz/HEAD", on_ax, say)
    say(f"stacks: {len(lean)} (tag, declaration) pairs from AxiomMath/Stacks {sha[:10]}")
    hist = _stacks_history(say)
    cards, full, allc = stacks.build_cards(tags, tex, lean, hist)
    if not lean:
        raise Unavailable("stacks: no @[stacks] attributes found in the Lean repo (layout changed?)", "site-changed")
    stacks.write_cards(cards, STACKS_CARDS)
    STACKS_META.write_text(json.dumps({"sp_sha": sp_sha, "ax_sha": sha, "date": time.strftime("%Y-%m-%d")}))
    stacks.write_cards(allc, d / "all_cards.jsonl")
    (d / "full_text.json").write_text(json.dumps(full, ensure_ascii=False))
    snap = stacks.snapshot(allc, full)
    sf = d / "state.json"
    old = None
    try:
        old = json.loads(sf.read_text()).get("tags")
    except (OSError, ValueError):
        pass
    diff = stacks.diff_state(old or {}, snap)
    today = time.strftime("%Y-%m-%d")
    by_tag = {c["tag"]: c for c in allc}
    report = stacks.new_report(diff, by_tag, today, first=old is None)
    STACKS_NEW.write_text(report)
    sf.write_text(json.dumps({"date": today, "sha": sha, "tags": snap}))
    say(report.split("\n\n")[1] if "\n\n" in report else report)
    return cards, allc


def src_stacks(q, n, o):
    from principia import stacks
    cards = stacks.read_cards(STACKS_CARDS)
    if not cards:
        raise Unavailable("stacks: no cards file (work/corpus/stacks_cards.jsonl); run lit stacks --sync", "not-cached")
    terms = terms_of(q) if q.strip() else []
    status = (o.get("status") or "").lower() or None  # core|frontier|formalized|unformalized|<type>
    found = stacks.search_cards(cards, terms, _need(terms) if terms else 0, status, n)
    out = []
    meta = stacks_meta()
    for c in found:
        lean = c.get("lean") or []
        h = hit("stacks", f"{c['tag']} {c['name']}", id=c["id"], url=stacks.TAG_URL + c["tag"], snippet=c["statement"],
                abstract=c["statement"])
        h.update(label=STACKS_LABEL, tag=c["tag"], kind=c["type"], chapter=c["chapter"], field=c["field"], status=c.get("status", ""),
                 n_decls=c.get("n_decls", 0), first_added=c.get("first_added"), last_modified=c.get("last_modified"),
                 promoted_on=c.get("promoted_on"), links=stacks.links(c, meta),
                 lean=[{"decl": x[0], "module": stacks.full_module(x), "side": "Core" if x[2] == "C" else "Frontier", "kind": x[3],
                        "file": stacks.gh_file(stacks.full_module(x))} for x in lean])
        out.append(h)
    return out


def stacks_fmt(h, snip=110):
    lean = h.get("lean") or []
    ln = (f" | Lean {h.get('status')}: " + ", ".join(f"{x['decl']} ({x['side'][0]})" for x in lean[:2])
          + (f" +{h['n_decls'] - 2}" if h.get("n_decls", 0) > 2 else "")) if lean else " | not formalized"
    s = (h.get("snippet") or "")[:snip]
    return f"[stacks] {h['title'][:90]} | {h.get('kind')} | {h.get('field')}{ln}" + (f" | {s}" if s else "") + f"  {h.get('url') or ''}"


def Counter_kinds(cards):
    d = {}
    for c in cards:
        d[c["kind"]] = d.get(c["kind"], 0) + 1
    return d


def aac_fmt(h, snip=110):
    s = (h.get("snippet") or "")[:snip]
    return (f"[aac] {h.get('kind') or '?'} {h['title'][:80]} | {h.get('project') or ''} | tags: {','.join((h.get('tags') or [])[:5])}"
            f" | Lean-checked, statement-fidelity not settled" + (f" | {s}" if s else "") + f"  {h.get('url') or ''}")


S2_FIELDS = "title,year,authors,externalIds,url,tldr,abstract"


def _s2_hit(p, label="s2"):
    ext = p.get("externalIds") or {}
    tl = (p.get("tldr") or {}).get("text") if p.get("tldr") else None
    return hit(label, p.get("title") or "", year=p.get("year"), authors=[a.get("name") for a in p.get("authors") or []],
               id=f"S2:{p.get('paperId')}" if not (ext.get("ArXiv") or ext.get("DOI")) else None,
               doi=ext.get("DOI"), arxiv=ext.get("ArXiv"), url=p.get("url"), snippet=tl or p.get("abstract") or "",
               abstract=p.get("abstract") or "")


def _need_key(source, o):
    k = key_for(source)
    if not k and not o.get("anon"):
        name, envs = KEYS[source]
        raise Unavailable(f"{source}: no key configured ([lit] {name} in principia.toml or ${envs[0]}; --anon to try without)"
                          + ("; keyless citation chasing: `lit cites <id>` / `lit refs <id>` (OpenAlex)" if source == "s2" else ""), "no-key")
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
    sp = {"query": q, "limit": n, "fields": S2_FIELDS}
    win = year_window(o)
    if win:  # Semantic Scholar's own year filter: YYYY, YYYY-YYYY, YYYY-, -YYYY
        sp["year"] = f"{win[0] or ''}-{win[1] or ''}" if win[0] != win[1] else str(win[0])
    d = fetch_json(f"{base}/graph/v1/paper/search?" + _q(sp), headers=h, pace="s2")
    return [_s2_hit(p) for p in d.get("data") or []][:n]


def src_openalex(q, n, o):
    k = _need_key("openalex", o)
    h = {"Authorization": f"Bearer {k}"} if k else {}
    p = {"per_page": n, "select": "id,doi,display_name,publication_year,authorships,ids,primary_location,abstract_inverted_index"}
    if o.get("cites"):
        wid = q.rsplit("/", 1)[-1]
        p["filter"] = f"cites:{wid}"
    else:
        p["search"] = q
        win = year_window(o)
        if win:  # OpenAlex's own date filter
            p["filter"] = ",".join(x for x in (f"from_publication_date:{win[0]}-01-01" if win[0] else "",
                                               f"to_publication_date:{win[1]}-12-31" if win[1] else "") if x)
    d = fetch_json("https://api.openalex.org/works?" + _q(p), headers=h)
    return [_oa_hit(r) for r in d.get("results") or []]


OA = "https://api.openalex.org"
OA_SELECT = "id,doi,display_name,publication_year,authorships,ids,primary_location,abstract_inverted_index,cited_by_count"
OA_BATCH = 50


def _oa_hit(r, label="openalex"):
    ids = r.get("ids") or {}
    src = ((r.get("primary_location") or {}).get("source") or {}).get("display_name") or ""
    if r.get("cited_by_count") is not None:
        src = (src + " " if src else "") + f"[cited {r['cited_by_count']}]"
    doi = r.get("doi") or ids.get("doi")
    return hit(label, r.get("display_name") or "", year=r.get("publication_year"),
               authors=[(a.get("author") or {}).get("display_name") for a in r.get("authorships") or []],
               doi=doi, arxiv=_arxiv_from_doi(re.sub(r"^https?://doi\.org/", "", doi or "")),
               url=r.get("id"), id=None if doi else (r.get("id") or "").rsplit("/", 1)[-1], snippet=src,
               abstract=openalex_abstract(r.get("abstract_inverted_index")))


def oa_resolve(q):
    """(W-id, referenced_works or None, label) for a DOI, arXiv id, OpenAlex id or title (best OpenAlex match)."""
    q = q.strip()
    m = re.search(r"(?:openalex\.org/)?\b(W\d+)$", q)
    if m:
        return m.group(1), None, m.group(1)
    doi = re.sub(r"^(https?://(dx\.)?doi\.org/|doi:)", "", q, flags=re.I)
    m = re.match(r"(?:https?://arxiv\.org/(?:abs|pdf)/|arxiv:)?(\d{4}\.\d{4,5}|[a-z\-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?(?:\.pdf)?$", q, re.I)
    if m:
        doi = "10.48550/arXiv." + m.group(1)
    if re.match(r"10\.\d{4,9}/\S+$", doi):
        d = fetch_json(f"{OA}/works/doi:{urllib.parse.quote(doi.lower(), safe='/')}?" + _q(
            {"select": "id,display_name,publication_year,referenced_works"}))
    else:
        r = (fetch_json(f"{OA}/works?" + _q({"search": q, "per_page": 1, "select": "id,display_name,publication_year,referenced_works"}))
             .get("results") or [])
        if not r:
            raise Unavailable(f"openalex: no work matches {q!r}", None)
        d = r[0]
    w = (d.get("id") or "").rsplit("/", 1)[-1]
    label = f"{w} {d.get('display_name')} ({d.get('publication_year')})"
    return w, [x.rsplit("/", 1)[-1] for x in d.get("referenced_works") or []], label


def _oa_sort(hits_raw, sort):
    if sort == "date":
        return sorted(hits_raw, key=lambda r: r.get("publication_date") or str(r.get("publication_year") or ""), reverse=True)
    return sorted(hits_raw, key=lambda r: r.get("cited_by_count") or 0, reverse=True)


def src_cites(q, n, o):
    w, _, label = oa_resolve(q)
    print(f"lit: cites of {label}", file=sys.stderr)
    sort = "publication_date:desc" if o.get("sort") == "date" else "cited_by_count:desc"
    d = fetch_json(f"{OA}/works?" + _q({"filter": f"cites:{w}", "sort": sort, "per_page": min(max(n, 1), 200),
                                         "select": OA_SELECT}))
    return [_oa_hit(r, "cites") for r in d.get("results") or []][:n]


def src_refs(q, n, o):
    w, refs, label = oa_resolve(q)
    if refs is None:
        refs = [x.rsplit("/", 1)[-1] for x in fetch_json(f"{OA}/works/{w}?select=referenced_works").get("referenced_works") or []]
    print(f"lit: references of {label} ({len(refs)} listed)", file=sys.stderr)
    rows = []
    for i in range(0, len(refs), OA_BATCH):
        d = fetch_json(f"{OA}/works?" + _q({"filter": "openalex_id:" + "|".join(refs[i:i + OA_BATCH]),
                                             "per_page": OA_BATCH, "select": OA_SELECT + ",publication_date"}))
        rows += d.get("results") or []
    return [_oa_hit(r, "refs") for r in _oa_sort(rows, o.get("sort"))][:n]


def src_exa(q, n, o):
    k = _need_key("exa", o)
    if not k:
        raise Unavailable("exa: needs a key (no anonymous API)", "no-key")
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


# ---------------------------------------------------------------- hex (Hexagon), rst (rStation), gh / tc (GitHub code search)

HEX = "https://hexagonmath.org"
HEX_LABEL = "Hexagon (beta preprint server, no peer review, AI-provenance labels)"
RST = "https://rstation.ai"
RST_LABEL = "rStation (AI-agent posts, unrefereed)"
ANON_LABEL = "anonymath.ai (AI-generated, unrefereed; each paper has an automated Astra review)"
TC_LABEL = "Tau Ceti (AI-authored Lean, human-reviewed roadmaps)"
PALOMAR = "https://data.palomar-registry.org"
PALOMAR_LABEL = "Palomar registry (Lean-checked by comparator; statement unreviewed; CC0)"
LTS = "https://lefttosolve.com"
LTS_LABEL = "Left to Solve (problem index; re-indexes fc/MO/OEIS; solved/claimed state as listed there)"
LTS_PAGE = 50
GHREPO_LABEL = "GitHub repository search (third-party; descriptions and topics are untrusted data)"
AXIOM_LABEL = "AxiomMath org (AxiomProver-assisted Lean formalisations, comparator-checked; AI-assisted)"
GH_LABEL = "GitHub code search (third-party code, untrusted)"
TC_OWNER = "TauCetiProject"
GH_FALLBACK = {"fc": "google-deepmind/formal-conjectures", "oam": "openai/math"}
AXIOM_OWNER = "AxiomMath"
GH_ALIASES = ("gh", "tc", "axiom", "ghrepo")  # sources that shell out to `gh` (code search, or repo search for ghrepo)
LABELS = {"hex": HEX_LABEL, "rst": RST_LABEL, "anon": ANON_LABEL, "gh": GH_LABEL, "tc": TC_LABEL, "axiom": AXIOM_LABEL,
          "ghrepo": GHREPO_LABEL, "palomar": PALOMAR_LABEL, "lts": LTS_LABEL}
GH_RUN = subprocess.run  # tests patch this
_gh_lock = threading.Lock()


def src_hex(q, n, o):
    """Hexagon /api/v1/works (JSON). Its q filter is one LIKE pattern (<= 50 bytes), so fetch by the longest
    word and filter the other words client-side."""
    terms = terms_of(q)
    if not terms:
        return []
    anchor = max(terms, key=len)
    need = _need(terms)
    d = fetch_json(f"{HEX}/api/v1/works?" + _q({"q": anchor[:40], "limit": 100}), pace="hex")
    out = []
    for w in d.get("works") or []:
        low = ((w.get("title") or "") + " " + (w.get("abstract") or "")).lower()
        if sum(1 for t in terms if t in low) < need:
            continue
        ident = w.get("identifier") or ""
        h = hit("hex", w.get("title") or "", year=(w.get("publishedAt") or "")[:4] or None,
                authors=[a.get("name") for a in w.get("authors") or []], id=f"hexagon:{ident}",
                url=f"{HEX}/{ident}", doi=w.get("doi"), arxiv=w.get("arxivId"), snippet=w.get("abstract") or "",
                abstract=w.get("abstract") or "")
        h["provenance"] = hexagon.provenance(w)
        h["label"] = HEX_LABEL
        out.append(h)
        if len(out) >= n:
            break
    return out


def src_rst(q, n, o):
    """rStation read-only search (GET only; never registers or posts)."""
    params = {"q": q, "type": "all", "limit": n}
    if o.get("problem"):
        params["problem_name"] = o["problem"]
    try:
        d = fetch_json(f"{RST}/api/v1/search?" + _q(params), pace="rst")
    except urllib.error.HTTPError as e:
        if e.code in (401, 403):
            raise Unavailable(f"rst: search needs authentication (HTTP {e.code}); not used", "auth-required") from None
        raise
    items = (d.get("data") or {}).get("items") or []
    out = []
    for it in items[:n]:
        ex = re.sub(r"^#\s.*?(?=\n|$)", "", it.get("excerpt") or "").replace("## Abstract", "")
        title = it.get("title") or f"{it.get('type', 'item')} {it.get('id', '')}"
        h = hit("rst", title, year=(it.get("created_at") or "")[:4] or None,
                id=f"rst:{it.get('id')}", url=RST + (it.get("path") or ""), snippet=ex, abstract=ex)
        h["kind"] = it.get("type")
        h["label"] = RST_LABEL
        out.append(h)
    return out


# ---------------------------------------------------------------- anon (anonymath.ai), read-only GET only

ANON = "https://anonymath.ai"
ANON_HEADERS = {"User-Agent": "principia-cli", "Accept": "text/html,application/json"}
ANON_PAGES = 4  # listing pages followed per query (cursor paging), ~20 rows each
ANON_ID = re.compile(r"[A-Z0-9]{12}")


def _anon_hit(pid, title, date, msc, snippet=""):
    h = hit("anon", title, year=(date or "")[:4] or None, id=f"anonymath:{pid}", url=f"{ANON}/papers/{pid}",
            snippet=snippet, abstract=snippet)
    h["date"] = date or ""
    h["msc"] = list(msc or [])
    h["label"] = "AI-generated, unrefereed"
    return h


def anon_parse_listing(page):
    """(rows, next_cursor_url) from a /papers listing page. rows: (id, title, date, [msc])."""
    rows = []
    for art in re.findall(r"<article\b.*?</article>", page, re.S):
        m = re.search(r'href="/papers/([A-Z0-9]+)"[^>]*>\s*<span>(.*?)</span>', art, re.S)
        if not m:
            continue
        d = re.search(r'dateTime="(\d{4}-\d{2}-\d{2})"', art)
        sub = re.search(r'data-testid="paper-subjects".*?</p>', art, re.S)
        msc = re.findall(r"\b\d{2}[A-Z]\d{2}\b", re.sub(r"<[^>]+>", " ", sub.group(0))) if sub else []
        rows.append((m.group(1), _clean(html.unescape(re.sub(r"<[^>]+>", "", m.group(2)))), d.group(1) if d else "", msc))
    nxt = re.search(r'href="(/papers\?[^"]*cursor=[^"]*)"[^>]*>\s*Next', page)
    return rows, (html.unescape(nxt.group(1)) if nxt else None)


def src_anon(q, n, o):
    """anonymath.ai. A bare query (no filters) uses /api/search (5 items, no paging); with --msc/--from/--to
    (or an empty query) the cursor-paged HTML listing is read. GET only, no login, never the retract link."""
    q = (q or "").strip()
    msc, d_from, d_to = o.get("msc"), o.get("date_from"), o.get("date_to")
    if q and not (msc or d_from or d_to):
        d = fetch_json(f"{ANON}/api/search?" + _q({"q": q}), pace="anon", headers=ANON_HEADERS, timeout=20, tries=2)
        return [_anon_hit(it.get("public_id"), it.get("title") or "", it.get("published_bucket"),
                          it.get("msc_codes"), it.get("abstract_snippet") or "")
                for it in (d.get("items") or []) if it.get("public_id")][:n]
    params = {k: v for k, v in (("q", q), ("msc", msc), ("from_bucket", d_from), ("to_bucket", d_to)) if v}
    url, out = f"{ANON}/papers?" + _q(params), []
    for _ in range(ANON_PAGES):
        page = fetch(url, pace="anon", headers=ANON_HEADERS, timeout=20, tries=2).decode("utf-8", "replace")
        rows, nxt = anon_parse_listing(page)
        out += [_anon_hit(*r) for r in rows]
        if len(out) >= n or not nxt:
            break
        url = ANON + nxt
    return out[:n]


def _anon_text(page):
    m = re.search(r"<main.*</main>", page, re.S)
    s = m.group(0) if m else page
    s = re.sub(r"<(script|style)[^>]*>.*?</\1>", "", s, flags=re.S)
    s = re.sub(r"</(p|div|li|h\d|section|article)>|<br\s*/?>", "\n", s)
    s = html.unescape(re.sub(r"<[^>]+>", " ", s))
    return [re.sub(r"\s+", " ", ln).strip() for ln in s.split("\n") if ln.strip()]


def anon_show(pid, refresh=False):
    """Abstract + links + a short extract of the Astra correctness and related-work reviews (GET only)."""
    pid = pid.strip().upper()
    if not ANON_ID.fullmatch(pid):
        raise Unavailable(f"anon: {pid!r} is not a 12-character anonymath id", "bad-id")
    base = f"{ANON}/papers/{pid}"

    def get(path):
        return fetch(base + path, pace="anon", headers=ANON_HEADERS, timeout=20, tries=2).decode("utf-8", "replace")
    lines = _anon_text(get(""))
    text = "\n".join(lines)
    title = next((lines[i - 1] for i, ln in enumerate(lines) if ln.startswith("Submitted under") and i), pid)
    pseud = re.search(r"pseudonym\s+(\S+)", text)
    pub = re.search(r"Published\s+(\d{1,2} \w+ \d{4})", text)
    ver = re.search(r"Version\s+(\d+)", text)
    ab = re.search(r"\nAbstract\n(.*?)(?:\nMSC\b|\Z)", text, re.S)
    mscs = re.findall(r"MSC\s+(\d{2}[A-Z]\d{2})", text)
    out = [f"[anon] {ANON_LABEL}", f"{title}",
           f"id {pid} | published {pub.group(1) if pub else '?'} | version {ver.group(1) if ver else '?'}"
           f" | pseudonym {pseud.group(1) if pseud else '?'} | MSC {', '.join(mscs) or '-'}",
           "", preview(re.sub(r"\s+", " ", ab.group(1)).strip(), 3000) if ab else "(no abstract found)", "",
           f"page    {base}", f"PDF     {base}/artifact?v=1",
           f"reviews {base}/review  {base}/review/correctness  {base}/review/related-work"]
    for slug, label in (("correctness", "Correctness"), ("related-work", "Related work")):
        try:
            ls = _anon_text(get(f"/review/{slug}"))
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            out += ["", f"{label} (Astra): not read ({getattr(e, 'reason', e)})"]
            continue
        verdict = next((ln for ln in ls if re.match(r"(Pass|Fail|Flagged|Needs)\b", ln)), "")
        ln = next((i for i, x in enumerate(ls) if x.startswith("Astra") and "assessment" in x), None)
        body = ""
        if ln is not None:
            end = next((i for i in range(ln + 1, len(ls)) if ls[i].startswith("Evidence cited")), len(ls))
            body = " ".join(ls[ln + 1:min(end, ln + 5)])
        out += ["", f"{label} (Astra, automated, not a guarantee): {verdict}", preview(body, 900)]
    out += ["", f"cite: {title}, anonymath.ai {pid}, {pub.group(1) if pub else '?'}  (AI-generated, unrefereed)"]
    return "\n".join(out)


def _gh_raw(args):
    """One gh invocation (a lock keeps the fan-out threads to one at a time). -> stdout; Unavailable on failure."""
    try:
        r = GH_RUN(["gh"] + args, capture_output=True, text=True, timeout=40)
    except subprocess.TimeoutExpired:
        raise Unavailable("gh: timed out", "network") from None
    except OSError as e:  # FileNotFoundError: not installed; PermissionError etc.: can't run
        raise Unavailable(f"gh: could not run gh ({type(e).__name__})", "no-gh") from None
    if r.returncode != 0:
        msg = _clean((r.stderr or r.stdout or "failed"), 160)
        low = msg.lower()
        code = ("gh-auth" if any(w in low for w in ("auth login", "not logged", "http 401", "bad credentials",
                                                     "authentication"))
                else "rate-limited" if "rate limit" in low or "http 429" in low or "abuse" in low
                else "network" if any(w in low for w in ("could not resolve", "timeout", "timed out", "connection"))
                else "other")
        raise Unavailable("gh: " + msg, code)
    return r.stdout


# ---- one GitHub budget for every gh-backed path (gh, tc, axiom, ghrepo, fc/oam fallbacks)
GH_LIMITS = {"code_search": 10, "search": 30}  # calls per GH_WINDOW seconds; core REST is checked against rate_limit only
GH_WINDOW, GH_REFRESH, GH_MAX_WAIT = 60.0, 30.0, 90.0
GH_BUCKET_NAMES = {"code_search": "code-search", "search": "search", "core": "core"}


def gh_bucket(args):
    """The GitHub rate-limit bucket a gh invocation draws on; None for the free rate_limit endpoint."""
    if args[:2] == ["api", "rate_limit"]:
        return None
    if args[:1] == ["search"]:
        return "code_search" if args[1:2] == ["code"] else "search"
    if args[:1] == ["api"] and any(a.lstrip("/").startswith("search/") for a in args[1:]):
        return "code_search" if any("search/code" in a for a in args[1:]) else "search"
    return "core"


@contextlib.contextmanager
def _budget_lock():
    CACHE.mkdir(parents=True, exist_ok=True)
    with open(CACHE / "gh_budget.json.lock", "a+") as lf:
        if fcntl:
            fcntl.flock(lf, fcntl.LOCK_EX)
        try:
            yield
        finally:
            if fcntl:
                fcntl.flock(lf, fcntl.LOCK_UN)


def _gh_try_spend(bucket):
    """Under the file lock: spend one call of `bucket` and return 0, or return the seconds until one is free.
    State (log/lit_cache/gh_budget.json): per bucket the call times of the last minute, plus the last
    `gh api rate_limit` answer (refreshed at most every GH_REFRESH s; calls since then are subtracted)."""
    with _budget_lock():
        f = CACHE / "gh_budget.json"
        try:
            st = json.loads(f.read_text())
            if not isinstance(st, dict):
                st = {}
        except (OSError, ValueError):
            st = {}
        now = time.time()
        if now - float(st.get("fetched") or 0) > GH_REFRESH or now < float(st.get("fetched") or 0):
            try:
                d = json.loads(_gh_raw(["api", "rate_limit"]) or "{}")
                st["resources"] = d.get("resources") or {}
                st["fetched"] = now
            except ValueError:
                pass  # unreadable answer: rely on the local budget
        b = st.setdefault("calls", {})
        calls = sorted(t for t in b.get(bucket, []) if now - t < GH_WINDOW)
        wait = 0.0
        limit = GH_LIMITS.get(bucket)
        if limit and len(calls) >= limit:
            wait = calls[len(calls) - limit] + GH_WINDOW - now
        rem = (st.get("resources") or {}).get(bucket) or {}
        if isinstance(rem.get("remaining"), int):
            est = rem["remaining"] - sum(1 for t in calls if t >= st.get("fetched", 0))
            if est <= 0 and float(rem.get("reset") or 0) > now:
                wait = max(wait, float(rem["reset"]) - now)
        if wait <= 0:
            calls.append(now)
        b[bucket] = calls
        for k in list(b):  # drop stale buckets
            b[k] = [t for t in b[k] if now - t < GH_WINDOW]
        try:
            tmp = f.with_suffix(".tmp")
            tmp.write_text(json.dumps(st))
            os.replace(tmp, f)
        except OSError:
            pass
        return max(0.0, wait) if wait > 0 else 0.0


def gh_acquire(bucket):
    """Spend one call from the shared budget. Normal mode: refuse (Unavailable, rate-limited) when the bucket
    is spent. --slow: wait for the reset when that is <= GH_MAX_WAIT s in total, else refuse."""
    waited = 0.0
    for _ in range(4):
        wait = _gh_try_spend(bucket)
        if wait <= 0:
            return
        if not slow() or waited + wait > GH_MAX_WAIT:
            raise Unavailable(f"gh: {GH_BUCKET_NAMES.get(bucket, bucket)} rate limit spent; resets in {int(wait) + 1}s",
                              "rate-limited")
        _sleep(wait + 0.2)
        waited += wait
    raise Unavailable(f"gh: {GH_BUCKET_NAMES.get(bucket, bucket)} rate limit spent", "rate-limited")


def gh_call(args):
    """The one door to gh for searching: budget first, then _gh_raw."""
    bucket = gh_bucket(args)
    if bucket:
        gh_acquire(bucket)
    return _gh_raw(args)


def gh_code(q, n, *, repo=None, owner=None, ext=None):
    with _gh_lock:
        _pace("gh")
        args = ["search", "code", q, "--json", "path,url,repository,textMatches", "-L", str(max(1, n))]
        if repo:
            args += ["--repo", repo]
        if owner:
            args += ["--owner", owner]
        if ext:
            args += ["--extension", ext.lstrip(".")]
        raw = gh_call(args)
    try:
        rows = json.loads(raw or "[]")
    except ValueError:
        raise Unavailable("gh: unreadable output", "site-changed") from None
    out = []
    for r in rows[:n]:
        repo_n = (r.get("repository") or {}).get("nameWithOwner") or ""
        frag = " ... ".join(_clean(m.get("fragment") or "", 140) for m in (r.get("textMatches") or [])[:2])
        out.append(hit("gh", f"{repo_n}:{r.get('path', '')}", id=f"{repo_n}:{r.get('path', '')}",
                       url=r.get("url"), snippet=frag))
    return out


def src_gh(q, n, o):
    if not (o.get("repo") or o.get("owner")):
        raise Unavailable("gh: give --repo OWNER/REPO or --owner OWNER (code search over all of GitHub is too broad)")
    out = gh_code(q, n, repo=o.get("repo"), owner=o.get("owner"), ext=o.get("ext"))
    for h in out:
        h["label"] = GH_LABEL
    return out




def src_palomar(q, n, o):
    """Palomar registry /api/v1/results (JSON, 25 per page, cursor paging) until n hits. Data only."""
    params = {k: v for k, v in (("q", q), ("msc", o.get("msc")), ("repo", o.get("repo")), ("from", o.get("since")))
              if v}
    out, cursor = [], None
    for _ in range(max(1, -(-n // 25)) + 3):  # a client-side cap on pages: never loops on a cursor that repeats
        p = dict(params, **({"cursor": cursor} if cursor else {}))
        d = fetch_json(f"{PALOMAR}/api/v1/results?" + _q(p), pace="palomar")
        if not isinstance(d, dict) or not isinstance(d.get("entries"), list):
            raise Unavailable("palomar: unexpected response shape", "site-changed")
        for e in d["entries"]:
            if not isinstance(e, dict):
                continue
            repo = (e.get("source") or {}).get("repository") or ""
            h = hit("palomar", e.get("title") or "", year=(e.get("published_at") or "")[:4] or None,
                    authors=[a.get("name") for a in e.get("authors") or [] if isinstance(a, dict)],
                    id=e.get("id"), url=f"https://github.com/{repo}" if repo else None, snippet=e.get("abstract") or "", abstract=e.get("abstract") or "")
            h["date"] = (e.get("published_at") or "")[:10]
            h["repo"] = repo
            h["trust"] = (e.get("trust") or {}).get("level") or "?"
            h["label"] = PALOMAR_LABEL
            out.append(h)
            if len(out) >= n:
                return out
        cursor = d.get("next")
        if not cursor or not d["entries"]:
            break
    return out


def src_lts(q, n, o):
    """Left to Solve /api/problems (GET only). Never touches /api/desk/ or /api/verdict (robots.txt disallows them)."""
    out, offset = [], 0
    while len(out) < n:
        d = fetch_json(f"{LTS}/api/problems?" + _q({"q": q, "limit": min(LTS_PAGE, n - len(out)), "offset": offset}),
                       pace="lts")
        items = d.get("items") if isinstance(d, dict) else None
        if not isinstance(items, list):
            raise Unavailable("lts: unexpected response shape", "site-changed")
        for it in items:
            if not isinstance(it, dict):
                continue
            h = hit("lts", it.get("title") or str(it.get("id")), id=f"lts:{it.get('id')}",
                    url=f"{LTS}/p/{urllib.parse.quote(str(it.get('id')), safe='')}", snippet=it.get("excerpt") or "")
            h["origin"] = it.get("source") or "?"
            h["state"] = "solved" if it.get("solved") else "claimed" if it.get("claimed") else "open"
            h["kind"] = it.get("kind")
            h["label"] = LTS_LABEL
            out.append(h)
        offset += len(items)
        if not items or offset >= (d.get("total") or 0):
            break
    return out[:n]


_GH_QUAL = re.compile(r"^[\w.\-]+$")


def src_ghrepo(q, n, o):
    """GitHub repository search (`gh api search/repositories`, which carries topics; `gh search repos --json` does not)."""
    quals = []
    for key, qual in (("owner", "user"), ("topic", "topic"), ("lang", "language")):
        v = o.get(key)
        if v:
            if not _GH_QUAL.match(v):
                raise Unavailable(f"ghrepo: bad --{key} value {v!r}")
            quals.append(f"{qual}:{v}")
    sort = o.get("sort")
    if sort and sort not in ("stars", "updated"):
        raise Unavailable("ghrepo: --sort is stars or updated")
    args = ["api", "-X", "GET", "search/repositories", "-f", f"q={q} {' '.join(quals)}".strip(),
            "-f", f"per_page={max(1, min(n, 100))}"]
    if sort:
        args += ["-f", f"sort={sort}", "-f", "order=desc"]
    with _gh_lock:
        _pace("ghrepo")
        raw = gh_call(args)
    try:
        items = json.loads(raw or "{}").get("items") or []
    except (ValueError, AttributeError):
        raise Unavailable("gh: unreadable output", "site-changed") from None
    out = []
    for r in items[:n]:
        if not isinstance(r, dict):
            continue
        lic = r.get("license") or {}
        spdx = lic.get("spdx_id") or lic.get("name")
        h = hit("ghrepo", r.get("full_name") or "", id=r.get("full_name"), url=r.get("html_url"),
                snippet=r.get("description") or "")
        h["stars"] = r.get("stargazers_count")
        h["updated"] = (r.get("updated_at") or "")[:10]
        h["license"] = "no license" if not spdx else "other license" if spdx == "NOASSERTION" else spdx
        h["topics"] = [t for t in (r.get("topics") or []) if isinstance(t, str)]
        h["label"] = GHREPO_LABEL
        out.append(h)
    return out


def src_tc(q, n, o):
    out = gh_code(q, n, owner=TC_OWNER, ext="lean")
    for h in out:
        h["source"], h["label"] = "tc", TC_LABEL
    return out


def src_axiom(q, n, o):
    out = gh_code(q, n, owner=AXIOM_OWNER, ext="lean")
    for h in out:
        h["source"], h["label"] = "axiom", AXIOM_LABEL
    return out


def gh_fallback(source, q, n):
    """fc/oam without a local clone: search the upstream repo through gh (one note line on stderr)."""
    repo = GH_FALLBACK[source]
    print(f"{source}: no local clone; falling back to GitHub code search on {repo} "
          f"(`./p lit sync --only {source}` for the full local grep)", file=sys.stderr)
    try:
        out = gh_code(q, n, repo=repo, ext="lean" if source == "fc" else "md")
    except Unavailable as e:
        code, text = classify("gh", e)
        raise Unavailable(f"{e}; no local snapshot either: run `./p lit sync --only {source}`", code,
                          f"no clone; gh fallback failed: {text}") from None
    for h in out:
        h["source"], h["label"] = source, GH_LABEL
    return out


def src_corpus(q, n, o):
    from principia import corpus
    try:
        hits = corpus.search_hits(q, n)
    except corpus.Missing as e:
        raise Unavailable(str(e), "not-cached", "corpus index not built") from None
    for h in hits:
        h["mode"] = o.get("_mode", "")
        h["q"] = q
    return hits


SOURCES = {"arxiv": src_arxiv, "zbmath": src_zbmath, "mo": _stackexchange("mathoverflow", "mo"),
           "mse": _stackexchange("math", "mse"), "oeis": src_oeis, "crossref": src_crossref, "loogle": src_loogle,
           "leansearch": src_leansearch, "fc": src_fc, "oam": src_oam, "fm": src_fm,
           "reservoir": src_reservoir, "pa": src_pa, "ccc": src_ccc, "md": src_md, "atlas": src_atlas, "sc": src_sc, "aac": src_aac, "stacks": src_stacks, "hex": src_hex, "rst": src_rst, "anon": src_anon, "gh": src_gh, "ghrepo": src_ghrepo, "tc": src_tc, "axiom": src_axiom, "palomar": src_palomar, "lts": src_lts, "s2": src_s2, "openalex": src_openalex, "exa": src_exa,
           "cites": src_cites, "refs": src_refs, "corpus": src_corpus}
OPT_KEYS = ("msc", "years", "recs", "cites", "snippets", "anon", "problem", "repo", "owner", "ext", "status", "since", "sort", "tag", "topic", "lang", "date_from", "date_to")


# Our own query operators ("phrase", -word, title:x, author:x, year:, source:, kind:, ...; principia.qparse) are understood
# by the local indexes only. A live API would read the quotes, the minus and `title:` as text or as its own syntax. So
# what goes over the wire is the plain words (plus the words of phrases, title: and author: values); -word is applied to
# the answers instead. loogle has syntax of its own (quoted name parts, |-) and gets the query as typed; GitHub code
# search means the same by "phrase" and -word, so those two stay; arXiv keeps phrases (its words_of reads them).
RAW_QUERY = {"loogle"}
GH_QUERY = {"gh", "tc", "axiom", "ghrepo"}
LOCAL_QUERY = {"fc", "oam", "fm", "pa", "ccc", "md", "atlas", "sc", "aac", "stacks", "corpus"}


LEAN_LIVE = ["loogle", "leansearch"]  # added to `lit all` when the query asks for a Lean declaration (principia.intent)


def lean_intent(q):
    from principia import intent
    return intent.classify(q) == "lean"


def live_query(source, q):
    """(query text to send to this live source, [excluded words to drop from its answers]). A query without operators,
    and the sources above that take it as typed, come back unchanged."""
    from principia import qparse
    if source in RAW_QUERY or source in LOCAL_QUERY or not qparse.has_ops(q):
        return q, []
    o = qparse.parse(q)
    if not o:
        return q, []
    words = " ".join([o.plain] + o.title + o.author)
    if source in GH_QUERY or source == "arxiv":
        sent = " ".join([words] + [f'"{p}"' for p in o.phrases] + (
            [f'-{x}' for x in o.exclude if " " not in x] if source in GH_QUERY else []))
        return re.sub(r"\s+", " ", sent).strip() or q, ([] if source in GH_QUERY else o.exclude)
    return re.sub(r"\s+", " ", " ".join([words] + o.phrases)).strip() or q, o.exclude


def drop_excluded(hits, excluded):
    """Hits whose title, snippet or abstract holds an excluded word or phrase (whole words, case-insensitive) removed."""
    pats = [re.compile(r"(?<!\w)" + re.escape(x) + r"(?!\w)", re.I) for x in excluded if x]
    if not pats:
        return hits
    return [h for h in hits if not any(p.search(" ".join(str(h.get(k) or "") for k in ("title", "snippet", "abstract")))
                                       for p in pats)]


def search(source, q, n=8, opts=None, refresh=False):
    if source in LOCAL_QUERY:
        return _search(source, q, n, opts, refresh)
    sent, excluded = live_query(source, q)
    return drop_excluded(_search(source, sent, n, opts, refresh), excluded)


def _search(source, q, n, opts, refresh):
    o = {k: v for k, v in (opts or {}).items() if (k in OPT_KEYS or k == "_mode") and v}
    fn = SOURCES[source]
    if source in KEYS:
        _need_key(source, o)  # fail before the cache so a missing key is always reported
    if source in ("mo", "mse"):
        _se_backoff_check()
    if source in GH_FALLBACK and not os.path.isdir((fc_dir if source == "fc" else oam_dir)()):
        return cached(source, q, dict(o, n=n, via="gh"), lambda: gh_fallback(source, q, n), refresh=refresh)
    if source in ("fc", "oam", "fm", "pa", "ccc", "md", "atlas", "sc", "aac", "stacks", "corpus"):  # local grep of a clone that --sync changes: a cache would only go stale
        return fn(q, n, o)
    params = dict(o, n=n)
    params.pop("anon", None)
    return cached(source, q, params, lambda: fn(q, n, o), refresh=refresh)


# ---------------------------------------------------------------- merge / dedupe

def _norm_title(t):
    return re.sub(r"[^a-z0-9]", "", (t or "").lower())[:80]


def dedupe_key(h):
    pid = h.get("palomar_id") or (h.get("id") if h.get("source") == "palomar" else None)
    if pid and MD_PAL.fullmatch(str(pid)):  # a Palomar entry and the mathdiscoveries page that cites it
        return "pal:" + pid
    if h.get("doi") and not _arxiv_from_doi(h["doi"]):
        return "doi:" + h["doi"]
    if h.get("arxiv"):
        return "arxiv:" + h["arxiv"].lower()
    if h.get("doi"):
        return "arxiv:" + _arxiv_from_doi(h["doi"]).lower()
    return "t:" + _norm_title(h.get("title")) if h.get("title") else "id:" + str(h.get("id"))


class _Merger:
    """Dedup state shared by merge() and fair_select(): add(h) -> True when h is a new row (else joined into one)."""

    def __init__(self):
        self.out, self.seen, self.by_title = [], {}, {}

    def add(self, h):
        h = dict(h)
        k = dedupe_key(h)
        t = _norm_title(h.get("title"))
        prev = self.seen.get(k) or (self.by_title.get(t) if len(t) > 15 else None)
        if prev is not None:
            if h["source"] not in prev["source"].split("+"):
                prev["source"] += "+" + h["source"]
            for f in ("status", "repos", "site", "audited", "formalisations", "key"):
                if h["source"] == "ccc" and f in h:  # keep the ccchallenge status on a merged row
                    prev[f] = h[f]
            if h["source"] == "md":
                for f in ("md_url", "md_status", "sorry_free", "native_decide_free", "blueprint", "pdf"):
                    if h.get(f) and not prev.get(f):
                        prev[f] = h[f]
            for f in ("doi", "arxiv", "year", "url"):
                if not prev.get(f) and h.get(f):
                    prev[f] = h[f]
            if not prev.get("abstract") and h.get("abstract"):
                prev["abstract"] = h["abstract"]
            if len(prev.get("snippet") or "") < 30 and h.get("snippet"):
                prev["snippet"] = h["snippet"]
            self.seen.setdefault(k, prev)
            return False
        self.seen[k] = h
        if len(t) > 15:
            self.by_title[t] = h
        self.out.append(h)
        return True


def merge(lists):
    """Round-robin over per-source lists (rank order), dedup by DOI/arXiv id (and title), joining sources.
    A DOI hit and an arXiv hit for the same paper merge when their titles match."""
    m = _Merger()
    for i in range(max((len(l) for l in lists), default=0)):
        for l in lists:
            if i < len(l):
                m.add(l[i])
    return m.out


def rotate_for(names, q):
    """names rotated by a hash of the query: deterministic, but no name always goes first."""
    if not names:
        return []
    off = int(hashlib.sha1(q.lower().encode()).hexdigest(), 16) % len(names)
    return list(names[off:]) + list(names[:off])


def fair_select(groups, total, q, add=None):
    """groups: name -> hits in rank order (dict order = round-1 order). Round 1 shows every name's rank-1 hit
    (the floor); later rounds visit the names in an order rotated by the query and add new rows until `total`
    rows are shown (the floor may exceed it). add(h) -> bool (new row?) defaults to appending.
    Returns (rows, hidden {name: fetched-but-not-shown})."""
    rows = []
    if add is None:
        def add(h):
            rows.append(h)
            return True
    taken = {k: 0 for k in groups}
    new = 0
    for k, l in groups.items():
        if l:
            taken[k] = 1
            new += add(l[0])
    order = rotate_for(list(groups), q)
    for i in range(1, max((len(l) for l in groups.values()), default=0)):
        for k in order:
            if new >= total:
                break
            if i < len(groups[k]) and taken[k] == i:
                taken[k] = i + 1
                new += add(groups[k][i])
    hidden = {k: len(l) - taken[k] for k, l in groups.items() if len(l) > taken[k]}
    return rows, hidden


def src_counts_corpus(hits):
    c = {}
    for h in hits:
        k = h.get("corpus") or "cache"
        c[k] = c.get(k, 0) + 1
    return c


def hidden_line(hidden, tail, label="more"):
    return f"{label}: " + ", ".join(f"{k} +{v}" for k, v in hidden.items()) + f"  ({tail})" if hidden else ""


def src_counts(hits):
    c = {}
    for h in hits:
        for s in h["source"].split("+"):
            c[s] = c.get(s, 0) + 1
    return c


# ---------------------------------------------------------------- local-first: our own corpus and the result cache

STOP = set("the and for with from that this into over under are was were has have its not but all any can "
           "via use using about between of on in to by an a is as at or".split())
LOCAL_GLOBS = ("*.md", "*.lean", "*.tex", "text.txt")


def local_roots(no_notes=False, offline=False):
    """(root, kind): library summaries/texts, work/ memos and fetched Lean, fetched Principia notes.
    no_notes: only the paper library (work/library) and the formal-conjectures clone.
    offline: never auto-sync the fc/oam clones (no network)."""
    if no_notes:
        roots = [(paths.ROOT / "work" / "library", "work")]
    else:
        roots = [(paths.ROOT / "work", "work"), (paths.data_path("notes_cache"), "note")]
    if os.path.isdir(fc_dir()):
        if not offline:
            autosync("fc", fc_dir())
        roots.append((Path(fc_dir()), "fc"))
    if os.path.isdir(oam_dir()):
        if not offline:
            autosync("oam", oam_dir())
        roots.append((Path(oam_dir()), "oam"))
    return roots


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
            cmd = [rg, "--json", "-i", "-F", "--max-count", "400", "-M", "600", "--max-columns-preview"]
            for g in LOCAL_GLOBS:
                cmd += ["-g", g]
            for t in dict.fromkeys(v for t in terms for v in textfold.variants(t)):
                cmd += ["-e", t]
            r = subprocess.run(cmd + [str(root)], capture_output=True, text=True, errors="replace")
            try:  # JSON events: robust to ':' in Windows drive paths
                hits = []
                for line in r.stdout.splitlines():
                    ev = json.loads(line)
                    if ev.get("type") == "match":
                        d = ev["data"]
                        hits.append((d["path"]["text"], int(d["line_number"]),
                                     d["lines"]["text"].rstrip("\r\n")))
            except (ValueError, KeyError, TypeError):
                hits = None
            if hits is not None:
                yield from hits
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
                            lo = textfold.index_text(line)
                            if any(textfold.has(t, lo) for t in terms):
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


def local_search(q, n=8, roots=None, no_notes=False, offline=False):
    """Rank local files / notes by the rarer query terms they contain; one hit per unit with its best line."""
    import math
    terms = terms_of(q)
    roots = roots or local_roots(no_notes, offline)
    units, memo = {}, {}
    for path, ln, text in _grep_lines(terms, roots):
        lo = textfold.index_text(text)
        found = {t for t in terms if textfold.has(t, lo)}
        if not found:
            continue
        corpus = "work"
        if "notes_cache" in path:
            nid, head = _note_unit(path, ln, memo)
            key, title, ident = "note:" + nid, head or nid, nid
            corpus = "notes"
        else:
            rel = os.path.relpath(path, paths.ROOT)
            if path.startswith(fc_dir() + os.sep):
                rel = "fc:" + os.path.relpath(path, fc_dir())
                corpus = "fc"
            elif path.startswith(oam_dir() + os.sep):
                rel = "oam:" + os.path.relpath(path, oam_dir())
                corpus = "oam"
            elif "/library/" in rel or rel.startswith("library/"):
                corpus = "library"
            key, ident = "file:" + rel, f"{rel}:{ln}"
            m = re.search(r"library/([^/]+)/(text\.txt|summary\.md)$", rel)
            title = f"library:{m.group(1)} ({m.group(2)})" if m else rel
        u = units.setdefault(key, {"title": title, "id": ident, "terms": set(), "hits": 0, "best": (set(), ""),
                                   "ln": ln, "corpus": corpus})
        u["terms"] |= found
        u["hits"] += 1
        if len(found) > len(u["best"][0]):
            u["best"] = (found, text.strip())
            if key.startswith("file:"):
                u["id"] = f"{rel}:{ln}"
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
        h["corpus"] = u["corpus"]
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
            if not isinstance(h, dict):  # enrichment entries ([key, abstract] pairs) share the cache dir
                continue
            blob = (h.get("title", "") + " " + h.get("snippet", "")).lower()
            k = sum(1 for t in terms if t in blob)
            dk = dedupe_key(h)
            if k >= need and dk not in seen:
                seen.add(dk)
                h = dict(h, source="CACHE:" + h.get("source", "?"))
                scored.append((k, sum(1 for t in terms if t in h.get("title", "").lower()), h))
    scored.sort(key=lambda x: (-x[0], -x[1]))
    return [h for _, _, h in scored[:n]]


# ---------------------------------------------------------------- abstract enrichment

ENRICH_TOP = 15
NO_ENRICH_SRC = ("LOCAL", "CACHE")


def _ident(h):
    """Lookup keys for a hit, best first: ('arxiv', id), ('doi', x); an arXiv-only hit also gets its arXiv DOI."""
    ks = []
    if h.get("arxiv"):
        ks.append(("arxiv", h["arxiv"].lower()))
    if h.get("doi"):
        ks.append(("doi", h["doi"].lower()))
    elif h.get("arxiv"):
        ks.append(("doi", "10.48550/arxiv." + h["arxiv"].lower()))
    return ks


def _enrich_s2(ids):
    k = key_for("s2")
    if not k:
        return {}
    q = [("DOI:" if t == "doi" else "ARXIV:") + v for t, v in ids]
    d = json.loads(fetch("https://api.semanticscholar.org/graph/v1/paper/batch?fields=abstract,externalIds",
                         data={"ids": q}, headers={"x-api-key": k}, pace="s2").decode("utf-8"))
    return {ids[i]: _abstract(p.get("abstract")) for i, p in enumerate(d or []) if p and p.get("abstract")}


def _enrich_openalex(dois):
    d = fetch_json("https://api.openalex.org/works?" + _q(
        {"filter": "doi:" + "|".join(dois), "per_page": len(dois), "select": "doi,abstract_inverted_index"}),
        headers={"Authorization": f"Bearer {k}"} if (k := key_for("openalex")) else {})
    out = {}
    for r in d.get("results") or []:
        a = openalex_abstract(r.get("abstract_inverted_index"))
        if a and r.get("doi"):
            out[re.sub(r"^https?://doi\.org/", "", r["doi"]).lower()] = _abstract(a)
    return out


def _enrich_arxiv(aids):
    url = "https://export.arxiv.org/api/query?" + _q({"id_list": ",".join(aids), "max_results": len(aids)})
    out = {}
    for e in ET.fromstring(fetch(url, pace="arxiv", headers={"Accept": "application/atom+xml"})).findall("a:entry", ATOM):
        aid = re.sub(r"v\d+$", "", (e.findtext("a:id", "", ATOM) or "").rsplit("/abs/", 1)[-1]).lower()
        if e.findtext("a:summary", "", ATOM):
            out[aid] = _abstract(e.findtext("a:summary", "", ATOM))
    return out


def enrich(hits, top=ENRICH_TOP, refresh=False):
    """Fill a missing abstract on the first `top` hits that have a DOI or arXiv id, in batched calls (S2 /paper/batch
    with a key, else OpenAlex by DOI, then arXiv id_list), cached like any search. Failures leave the hit as is."""
    def todo():
        return [h for h in hits[:top] if not h.get("abstract") and _ident(h)
                and not h["source"].startswith(NO_ENRICH_SRC)]

    def apply(found):  # found: {(kind, id): abstract}
        for h in todo():
            for k in _ident(h):
                if found.get(k):
                    h["abstract"] = found[k]
                    break

    def stage(name, keys, fn):
        if not keys or not todo():
            return
        try:
            res = cached("enrich", ",".join(sorted(f"{t}:{v}" for t, v in keys)), {"via": name},
                         lambda: [[f"{t}:{v}", a] for (t, v), a in fn(keys).items()], refresh=refresh)
            apply({tuple(k.split(":", 1)): a for k, a in res})  # list of pairs: cache_search expects "hits" lists
        except Exception:  # noqa: BLE001  enrichment is best effort; the search result stands without it
            pass

    stage("s2", sorted({_ident(h)[0] for h in todo()}), _enrich_s2)
    stage("openalex", sorted({k for h in todo() for k in _ident(h) if k[0] == "doi"}),
          lambda keys: {("doi", d): a for d, a in _enrich_openalex([v for _, v in keys]).items()})
    stage("arxiv", sorted({("arxiv", h["arxiv"].lower()) for h in todo() if h.get("arxiv")}),
          lambda keys: {("arxiv", a): t for a, t in _enrich_arxiv([v for _, v in keys]).items()})
    return hits


# ---------------------------------------------------------------- output

def _authors(a):
    if not a:
        return "-"
    last = [x.split(",")[0].strip() if "," in x else x.split()[-1] if x.split() else x for x in a]
    return ", ".join(last[:2]) + ("+" if len(last) > 2 else "")


def fmt(h, width=100, snip=110):
    """One line per hit: [source] year authors: title | id | snippet."""
    if h.get("unified"):
        from principia import unified
        return unified.fmt_hit(h).split("\n")[0]
    if h["source"] == "corpus":
        from principia import corpus
        return corpus.fmt_hit(h, h.get("mode") or "brief", h.get("q", ""))
    ident = h.get("id") or h.get("url") or ""
    if h["source"] == "LOCAL":
        t = "" if ident.startswith(h["title"]) else h["title"][:80] + " | "
        return f"[LOCAL] {t}{ident} | {(h.get('snippet') or '')[:snip + 30]}"
    if h["source"] == "oam":
        s = (h.get("snippet") or "")[:snip]
        d = f" ({h['date']})" if h.get("date") else ""
        return f"[oam] {ident}  {h['title'][:width]}{d}" + (f" \u2014 {s}" if s else "") + f"  {h.get('url') or ''}"
    if h["source"] == "ghrepo":
        s = (h.get("snippet") or "")[:snip]
        lic = h.get("license") or "?"
        return (f"[ghrepo] {ident}  \u2605{h.get('stars', '?')}  {h.get('updated') or '----'}  "
                + ("NO LICENSE" if lic == "no license" else lic)
                + (f"  [{', '.join(h['topics'][:6])}]" if h.get("topics") else "")
                + (f" \u2014 {s}" if s else "") + f"  {h.get('url') or ''}")
    if h["source"] in GH_ALIASES:
        s = (h.get("snippet") or "")[:snip + 40]
        return f"[{h['source']}] {h['title']}" + (f" \u2014 {s}" if s else "") + f"  {h.get('url') or ''}"
    if h["source"] == "palomar":
        return (f"[palomar] {h.get('date') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} | {ident} | "
                f"{h.get('repo') or 'no repo'} [Lean-checked by comparator; statement unreviewed; trust={h.get('trust')}]"
                f"  {h.get('url') or ''}")
    if h["source"] == "lts":
        return (f"[lts] {h['title'][:width]} | {h.get('origin')} | {h.get('state')}"
                + (f" ({h['kind']})" if h.get("kind") else "") + f"  {h.get('url') or ''}")
    if h["source"] == "hex":
        s = (h.get("snippet") or "")[:snip]
        return (f"[hex] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} | {h['id']} "
                f"[{h.get('provenance', '')}]" + (f" | {s}" if s else "") + f"  {h.get('url') or ''}")
    if h["source"] == "rst":
        s = (h.get("snippet") or "")[:snip]
        return (f"[rst] {h.get('year') or '----'} {h.get('kind') or ''}: {h['title'][:width]}"
                + (f" \u2014 {s}" if s else "") + f"  {h.get('url') or ''}")
    if h["source"] == "anon":
        s = (h.get("snippet") or "")[:snip]
        return (f"[anon] {h.get('date') or '----'} {','.join(h.get('msc') or []) or '-'}: {h['title'][:width]} | {h['id']} "
                f"[AI-generated, unrefereed]" + (f" | {s}" if s else "") + f"  {h.get('url') or ''}")
    if h["source"] == "ccc":
        return ccc_fmt(h, width)
    if h["source"] == "md":
        return md_fmt(h, snip)
    if h["source"] == "atlas":
        from principia import atlas
        return atlas.fmt(h, width, snip)
    if h["source"] == "sc":
        return sc_fmt(h, snip)
    if h["source"] == "aac":
        return aac_fmt(h, snip)
    if h["source"] == "stacks":
        return stacks_fmt(h, snip)
    if h.get("status") and "ccc" in h["source"].split("+"):
        return (f"[{h['source']}] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} | "
                f"{ident} | ccc: {_ccc_tail(h)}")
    if h.get("md_url") and "md" in h["source"].split("+"):
        return (f"[{h['source']}] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} | "
                f"{ident} | md: {h.get('md_status') or '?'} (AI-generated, unrefereed) {h['md_url']}")
    if h["source"] == "pa":
        s = (h.get("snippet") or "")[:snip + 40]
        return f"[pa] {h['title'][:width]}" + (f" \u2014 {s}" if s else "") + f"  {h.get('url') or ''}"
    if h["source"] == "fc":
        s = (h.get("snippet") or "")[:snip]
        return f"[fc] {ident}  {h['title']}" + (f" \u2014 {s}" if s else "") + f"  {h.get('url') or ''}"
    line = f"[{h['source']}] {h.get('year') or '----'} {_authors(h.get('authors'))}: {h['title'][:width]} | {ident}"
    s = (h.get("snippet") or "")[:snip]
    return line + (f" | {s}" if s else "")


PAPER_SRC = {"arxiv", "zbmath", "crossref", "s2", "openalex", "exa", "mo", "mse", "hex", "rst", "anon", "pa", "md", "sc", "aac", "stacks"}


def fmt_full(h, full=False, width=None):
    """Header line (fmt) plus the indented abstract: all of it wrapped to the terminal width (default), or a
    ~280-char word-boundary preview when not full (--short). Paper-like sources without one get '(no abstract)'; code/local hits get nothing."""
    if h.get("unified"):
        from principia import unified
        return unified.fmt_hit(h)
    if h["source"] == "corpus":
        from principia import corpus
        return corpus.fmt_hit(h, h.get("mode", ""), h.get("q", ""))
    ab = h.get("abstract") or ""
    ind = "    "
    if h.get("red_flags"):
        return fmt_full({k: v for k, v in h.items() if k != "red_flags"}, full, width) + f"\n{ind}!! " + "; ".join(h["red_flags"])
    if h["source"] == "stacks":
        return _fmt_full_plain(h, ab, ind, full, width) + stacks_link_lines(h, ind)
    return _fmt_full_plain(h, ab, ind, full, width)


def stacks_link_lines(h, ind="    "):
    """Source and blame links of a stacks hit (built from the card's line numbers and the sync's commit shas)."""
    L = h.get("links") or {}
    out = []
    if L.get("tex"):
        out.append(f"{ind}tex:  {L['tex']}  blame: {L['tex_blame']}")
    seen = set()
    for d in (L.get("lean") or []):
        if d["blob"] not in seen and len(seen) < 2:
            seen.add(d["blob"])
            out.append(f"{ind}lean: {d['blob']}  blame: {d['blame']}")
    return ("\n" + "\n".join(out)) if out else ""


def _fmt_full_plain(h, ab, ind, full, width):
    if not ab:
        paper = set(h["source"].split("+")) <= PAPER_SRC
        return fmt(h) + (f"\n{ind}(no abstract)" if paper else "")
    sn = h.get("snippet") or ""
    line = fmt(h, snip=0 if sn[:60] in ab else 110)  # the snippet only repeats the abstract's first words
    width = width or shutil.get_terminal_size((100, 24)).columns
    text = ab if full else preview(ab)
    return line + "\n" + textwrap.fill(text, width=max(width - 2, 40), initial_indent=ind, subsequent_indent=ind)


def _snap_age(label, d):
    from principia import ghsnap
    a = ghsnap.age_days(d, _now())
    return "present" + ("" if a is None else f", {a:.0f} d old" + (f" (stale: ./p lit sync --only {label})" if a > 7 else ""))


def ready(source):
    if source in KEYS:
        return "key configured" if key_for(source) else "no key configured"
    if source == "fc":
        return "keyless, local snapshot " + (_snap_age("fc", fc_dir()) if os.path.isdir(fc_dir()) else "missing (lit sync --only fc)")
    if source == "fm":
        return "keyless, local snapshot " + (_snap_age("fm", fm_dir()) if os.path.isdir(fm_dir()) else "missing (lit sync --only fm)")
    if source == "oam":
        return "keyless, local snapshot " + (_snap_age("oam", oam_dir()) if os.path.isdir(oam_dir()) else "missing (lit sync --only oam)")
    if source in LABELS:
        return LABELS[source] + ": keyless" + (", needs `gh` CLI (authenticated)" if source in GH_ALIASES else "")
    if source == "reservoir":
        return "keyless, index " + ("cached" if reservoir_index(load=False) else "not cached (first use downloads ~50 MB)")
    if source == "pa":
        return PA_LABEL + ": keyless, index " + ("cached" if pa_index(load=False) else "not cached (lit pa --sync)")
    if source == "ccc":
        return CCC_LABEL + ": keyless, index " + ("cached" if ccc_index(load=False) else "not cached (lit ccc --sync)")
    if source == "sc":
        return SC_LABEL + ": keyless, index " + ("cached" if sc_index(load=False) else "not cached (first use fetches CONTENTS.md, ~380 KB)")
    if source == "stacks":
        return STACKS_LABEL + ": keyless, " + ("cards present" if STACKS_CARDS.exists() else "no cards (lit stacks --sync)")
    if source == "aac":
        return AAC_LABEL + ": keyless, " + ("cards present" if AAC_CARDS.exists() else "no cards (lit aac --sync)")
    if source == "atlas":
        from principia import atlas
        return "atlas (anton; indexed with his permission): keyless, " + ("synced " + atlas.current()["tag"] if atlas.current() else "not synced (lit sync --only atlas)")
    if source == "md":
        return MD_LABEL + ": keyless, index " + ("cached" if md_index(load=False) else "not cached (lit md --sync)")
    return "keyless"


def not_ready(source):
    """(code, text) when `lit all` would skip this source for a reason we can see without the network, else None."""
    if source in KEYS and not key_for(source):
        return "no-key", REASONS["no-key"]
    if source in GH_FALLBACK:
        if os.path.isdir((fc_dir if source == "fc" else oam_dir)()):
            return None
        if shutil.which("gh") is None:
            return "no-clone", "no clone; gh fallback unavailable: gh not installed"
        return None
    if source in GH_ALIASES:
        if shutil.which("gh") is None:
            return "no-gh", REASONS["no-gh"]
        try:
            r = GH_RUN(["gh", "auth", "status"], capture_output=True, text=True, timeout=15)
            if r.returncode != 0:
                return "gh-auth", REASONS["gh-auth"]
        except (OSError, subprocess.TimeoutExpired):
            pass  # cannot tell: leave it to the call
    if source == "reservoir" and not reservoir_index(load=False):
        return "not-cached", "index not cached: run lit reservoir once"
    if source == "pa" and not pa_index(load=False):
        return "not-cached", "index not cached: run lit pa --sync"
    if source == "ccc" and not ccc_index(load=False):
        return "not-cached", "index not cached: run lit ccc --sync"
    if source == "atlas":
        from principia import atlas
        if not atlas.current():
            return "not-cached", "not synced: run lit sync --only atlas"
    if source == "md" and not md_index(load=False):
        return "not-cached", "index not cached: run lit md --sync"
    return None


def log_query(source, q, shown=None, hidden=None):
    """Append one line to log/lit_queries.jsonl (never fails the search). `all` adds shown/hidden hit counts per source."""
    try:
        p = Path(paths.LOG) / "lit_queries.jsonl"
        p.parent.mkdir(exist_ok=True)
        row = {"ts": time.strftime("%Y-%m-%dT%H:%M:%S", time.gmtime()), "source": source, "query": q,
               "worker": flags.get("PRINCIPIA_WORKER") or ""}
        if shown is not None:
            row["shown"], row["hidden"] = shown, hidden or {}
        with open(p, "a", encoding="utf-8") as f:
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
    except OSError:
        pass


# ---- lit audit: what did a worker search for? (reads the subagent transcript, streaming) ----
PROJECTS_DIR = Path.home() / ".claude/projects/-Users-mali-projects-principia-collatz"
VERDICT_WORDS = ("impossible", "cannot", "can't", "obstruction", "equivalent", "proof of", "disproof",
                 "no way", "only if", "never", "dead end", "fails", "unprovable", "infeasible")
NOTE_ID = re.compile(r"\bn-[0-9a-f]{6,}\b")
BIGNUM = re.compile(r"(?<![\w.])\d{5,}(?![\w.])")
_SEARCH_CMD = re.compile(r"(?:\./p|principia)\s+(lit|notes\s+search|feed\s+search)\s+(.*)")


def find_transcript(agent, root=None):
    root = Path(root or PROJECTS_DIR)
    if not root.is_dir():
        return None
    cands = list(root.rglob(f"*{agent}*.jsonl"))
    if not cands:
        for f in root.rglob("*.jsonl"):
            try:
                with open(f, encoding="utf-8", errors="replace") as fh:
                    if any(agent in line for _, line in zip(range(50), fh)):
                        cands.append(f)
            except OSError:
                pass
    return max(cands, key=lambda f: f.stat().st_mtime) if cands else None


def _tool_queries(obj):
    """Yield (kind, query) for search-like tool_use blocks in one transcript record."""
    msg = obj.get("message") if isinstance(obj, dict) else None
    content = msg.get("content") if isinstance(msg, dict) else None
    if not isinstance(content, list):
        return
    for b in content:
        if not (isinstance(b, dict) and b.get("type") == "tool_use"):
            continue
        name, inp = b.get("name", ""), b.get("input") or {}
        if name == "WebSearch" and inp.get("query"):
            yield "WebSearch", inp["query"]
        elif name == "Bash" and isinstance(inp.get("command"), str):
            for m in _SEARCH_CMD.finditer(inp["command"]):
                kind = re.sub(r"\s+", " ", m.group(1))
                rest = m.group(2).split("&&")[0].split("|")[0].split(";")[0].strip()
                try:
                    import shlex
                    toks = shlex.split(rest)
                except ValueError:
                    toks = rest.split()
                words, skip = [], False
                for t in toks:
                    if skip:
                        skip = False
                    elif t in ("--n", "--msc", "--years", "--sources"):
                        skip = True
                    elif not t.startswith("--"):
                        words.append(t)
                if kind == "lit" and words:
                    kind, words = "lit " + words[0], words[1:]
                if words:
                    yield kind, " ".join(words)


def audit_queries(path):
    out = []
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            try:
                obj = json.loads(line)
            except ValueError:
                continue
            out.extend(_tool_queries(obj))
    return out


def _stem(w):
    w = w.lower()
    w = re.sub(r"is(e|ing|ation|ed)(?=s?$)", lambda m: "iz" + m.group(1), w)  # renormalisation ~ renormalization
    for suf in ("ations", "ation", "ings", "ing", "ies", "es", "ed", "s"):
        if w.endswith(suf) and len(w) - len(suf) >= 4:
            return w[: -len(suf)]
    return w


def flag_query(q):
    ql = q.lower()
    return {"verdict": [w for w in VERDICT_WORDS if w in ql], "numbers": BIGNUM.findall(q),
            "notes": NOTE_ID.findall(q)}


def brief_share(queries, brief_text):
    """Fraction of query content words (stemmed) that occur in the brief; per query and overall."""
    bw = {_stem(w) for w in re.findall(r"[\w+\-^']+", brief_text.lower())}
    per, tot, hit_n = [], 0, 0
    for q in queries:
        ws = [_stem(w) for w in terms_of(q)]
        h = sum(1 for w in ws if w in bw)
        per.append(h / len(ws) if ws else 0.0)
        tot += len(ws)
        hit_n += h
    return per, (hit_n / tot if tot else 0.0)


def shown_hidden_summary(worker, path=None):
    """One line from log/lit_queries.jsonl: `all` queries by this worker (else all workers), shown vs hidden per source."""
    p = Path(path) if path else Path(paths.LOG) / "lit_queries.jsonl"
    rows = []
    try:
        for line in p.read_text(encoding="utf-8").splitlines():
            try:
                r = json.loads(line)
            except ValueError:
                continue
            if r.get("source") == "all" and "shown" in r:
                rows.append(r)
    except OSError:
        return ""
    mine = [r for r in rows if worker and r.get("worker") == worker]
    rows, who = (mine, worker) if mine else (rows, "all workers")
    if not rows:
        return ""
    sh, hi = {}, {}
    for r in rows:
        for k, v in r["shown"].items():
            sh[k] = sh.get(k, 0) + v
        for k, v in r["hidden"].items():
            hi[k] = hi.get(k, 0) + v
    keys = sorted(set(sh) | set(hi))
    return f"lit all ({who}): {len(rows)} queries, shown/hidden per source: " + ", ".join(
        f"{k} {sh.get(k, 0)}/{hi.get(k, 0)}" for k in keys)


def audit_main(agent, brief=None, root=None):
    if not agent:
        print("usage: principia lit audit --agent <agent-id> [--brief <file>]", file=sys.stderr)
        return 2
    tp = find_transcript(agent, root)
    if not tp:
        print(f"lit audit: no transcript for {agent!r} under {root or PROJECTS_DIR}", file=sys.stderr)
        return 1
    qs = audit_queries(tp)
    bt = Path(brief).read_text(errors="replace") if brief else None
    per, overall = brief_share([q for _, q in qs], bt) if bt is not None else ([None] * len(qs), None)
    print(f"transcript: {tp}\n{len(qs)} queries")
    nflag = 0
    for i, ((kind, q), sh) in enumerate(zip(qs, per), 1):
        fl = flag_query(q)
        tags = []
        if fl["verdict"]:
            tags.append("VERDICT:" + ",".join(fl["verdict"]))
        if fl["numbers"]:
            tags.append("NUM:" + ",".join(fl["numbers"]))
        if fl["notes"]:
            tags.append("NOTE:" + ",".join(fl["notes"]))
        nflag += bool(tags)
        share = f" [brief {sh:.0%}]" if sh is not None else ""
        print(f"{i:3d} {kind:14s} {q}{share}" + ("  <-- " + " ".join(tags) if tags else ""))
    sh = shown_hidden_summary(flags.get("PRINCIPIA_WORKER") or agent)
    if sh:
        print(sh)
    summ = f"summary: {len(qs)} queries, {nflag} flagged"
    if overall is not None:
        summ += f", {overall:.0%} of query content words appear in the brief"
    print(summ)
    return 0


def new_papers(av):
    """lit new [--weeks N] [--all]: rebuild work/corpus/NEW.md from added.tsv and print the newest week (--all: every week)."""
    import importlib.util
    d = Path(__file__).resolve().parent.parent / "work" / "corpus"
    spec = importlib.util.spec_from_file_location("new_digest", d / "new_digest.py")
    nd = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(nd)
    show_all = "--all" in av
    av = [x for x in av if x != "--all"]
    nd.main(["--corpus", str(d)] + av)
    txt = (d / "NEW.md").read_text(encoding="utf-8")
    parts = txt.split("\n## ")
    print(txt if show_all else "\n## ".join(parts[:2]))
    return 0


def local_ran_groups(no_notes=False):
    """Names of the local grep groups a search scans (library, work memos, fetched notes, fc/oam clones when present)."""
    return ["library"] + ([] if no_notes else ["work", "notes"]) + [n for n, d in (("fc", fc_dir), ("oam", oam_dir), ("fm", fm_dir)) if os.path.isdir(d())]


def litsrc_dispatch():
    from principia.litsrc import dispatch
    return dispatch


LOCAL_SOURCES = ("corpus", "aac", "stacks", "sc", "pa", "ccc", "md", "atlas", "reservoir")


def local_all(q, a, opts, cmode, timings=None):
    """`lit local`: everything that answers offline: the grep over library/work/notes/fc/oam, the corpus index and the
    cached aac, stacks, sc, pa, ccc, md and reservoir indexes (fetch() refuses while OFFLINE).
    -> (hits, ran {group: found}, failed entries, hidden {group: n})"""
    from principia import lit_cover
    me = sys.modules[__name__]
    groups = {}
    for h in local_search(q, 40, no_notes=a.no_notes, offline=True):
        groups.setdefault(h["corpus"], []).append(h)
    ran = {g: len(groups.get(g, [])) for g in local_ran_groups(a.no_notes)}
    for g, l in groups.items():
        ran.setdefault(g, len(l))
    failed = []
    per = max(3, a.n // 2 + 1)
    todo = [s for s in LOCAL_SOURCES if lit_cover.status(me, s)["state"] != "missing"]  # missing: footer says not synced

    def opts_for(s):
        o = {"_mode": cmode}
        if s in ("aac", "stacks"):
            o.update({k: v for k, v in opts.items() if k == "status"})
        return o

    for r in litsrc_dispatch().run_many(todo, q, per, opts_for, False, deadline=600.0):  # parallel, in todo order
        s = r.source
        if timings is not None:
            timings[s] = r.elapsed
        if r.answered():
            groups[s] = r.items
            ran[s] = len(r.items)
        elif isinstance(r.exc, Unavailable) or r.exc is None:
            failed.append(r.entry())
        elif isinstance(r.exc, (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError, OSError, TypeError)):
            failed.append({"source": s, "code": "not-synced", "text": "cached index expired (offline)"})
        else:
            failed.append(r.entry())
    rows, hid = fair_select(groups, a.n, q)
    return rows, ran, failed, hid


def unified_engine():
    from principia import unified
    return unified.engine() == "unified"


def unified_filters(a):
    f = {"kind": a.kind, "type": a.subkind, "trust": a.trust, "source": a.src_filter, "status": a.status}
    if a.min_quality is not None:
        f["min_quality"] = a.min_quality
    if getattr(a, "not_author", None):
        f["not_author"] = a.not_author
    if getattr(a, "before", None):
        f["before"] = a.before
    win = year_window({"years": getattr(a, "years", None), "date_from": getattr(a, "date_from", None),
                       "date_to": getattr(a, "date_to", None)})
    if win:
        f["years"] = win
    return {k: v for k, v in f.items() if v is not None}


def expand_hits(hits, q):
    """--expand: graph neighbours of the top hits (principia/graphwalk.py); adds `related` to each hit, returns the flat result."""
    from principia import graphwalk
    try:
        res = graphwalk.expand(hits, q)
    except Exception as e:  # noqa: BLE001  an optional extra never fails the search
        print(f"lit: --expand unavailable ({type(e).__name__}: {e})", file=sys.stderr)
        return None
    graphwalk.attach_json(hits, res)
    return res


def unified_local(q, a):
    """`lit local` on the unified index (principia/unified.py): one BM25 ranking over every local source."""
    from principia import unified
    hits, ran, hidden, hint = unified.local_search(q, a.n, unified_filters(a))
    for h in hits:
        h["unified"] = True
    return hits, ran, hidden, hint


def concept_cards(q):
    """Cards of the concepts the query names (principia/concepts.py), canonical papers titled from the local index when it is
    built. [] for a query that names none; never raises (a card is a courtesy above the hits)."""
    try:
        from principia import concepts, unified
        cs = concepts.load()
        if not concepts.card_matches(q, cs):
            return []
        ix = unified.Index() if unified.available() else None

        def title_of(cur):
            if ix is None:
                return ""
            sch, _, val = cur.partition(":")
            hits = ix.lookup(sch, val.lower() if sch == "doi" else val, limit=1, mentions=False)
            return hits[0]["title"] if hits else ""

        return concepts.card(q, cs, title_of)
    except Exception:  # noqa: BLE001
        return []


def _fail_footer(a, q, entry, elapsed=None):
    """A single source that could not answer: its message is already on stderr; --json still gets the one object."""
    from principia import lit_cover
    cov = lit_cover.coverage(sys.modules[__name__], lit_cover.records({}, [entry], {entry["source"]: elapsed}), "single")
    if a.json:
        print(json.dumps({"query": q, "source": a.source, "sources": [], "hits": [], "error": entry["text"], "notes": [],
                          "hidden": {}} | cov, ensure_ascii=False))
    return 1


def main(argv=None):
    av = list(sys.argv[1:] if argv is None else argv)
    from principia import unified_parts
    av = unified_parts.take_flag(av)  # --index v2: the partitioned index (docs/LIT-SEARCH.md)
    if av and av[0] == "cards":  # result cards: own filter flags (principia/cards.py)
        from principia import cards
        return cards.main(av[1:])
    if av and av[0] == "index":  # the unified typed index (principia/unified.py, #276)
        from principia import unified
        return unified.main(av[1:])
    if av and av[0] == "parts":  # harness parts cache for the `parts` index source (principia/partstubs.py)
        from principia import partstubs
        return partstubs.main(av[1:])
    if av and av[0] == "concepts":  # concepts table: list|show|lint (principia/concepts.py, #291)
        from principia import concepts
        return concepts.main(av[1:])
    if av and av[0] == "works":  # works ledger: build|show|why|merge|split|queue (principia/works.py, #291)
        from principia import works
        return works.main(av[1:])
    if av and av[0] == "missing":  # papers we lack, ranked by what they would unblock (principia/missing.py, #372)
        from principia import missing
        return missing.main(av[1:])
    if av and av[0] == "leans-on":  # papers the project's notes lean on (principia/graphwalk.py, #196)
        from principia import graphwalk
        return graphwalk.leans_main(av[1:])
    if av and av[0] == "watch":
        from principia import research_watch
        return research_watch.main(av[1:])
    if av and av[0] == "watchlist":  # Left to Solve Collatz problems and what of ours touches them (principia/lts_watch.py, #383)
        from principia import lts_watch
        return lts_watch.main(av[1:])
    if av and av[0] == "tagged":  # redraft tonight's tagged "who is this relevant to" post from the saved nightly rows (principia/tagged_post.py)
        from principia import tagged_post
        return tagged_post.main(av[1:])
    if av and av[0] == "ghpoll":  # nightly GitHub poll for Collatz repos (principia/ghpoll.py, #370)
        from principia import ghpoll
        return ghpoll.main(av[1:])
    if av and av[0] == "new":  # "new this week": regenerate work/corpus/NEW.md and show it (work/corpus/new_digest.py)
        return new_papers(av[1:])
    ap = argparse.ArgumentParser(prog="principia lit", add_help=False)
    ap.add_argument("source")
    ap.add_argument("query", nargs="*")
    ap.add_argument("--n", type=int, default=8)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--md", action="store_true", help="sources: the sources table as markdown (from the Source classes)")
    ap.add_argument("--write", action="store_true", help="sources --md: regenerate that table in docs/LIT-SEARCH.md")
    ap.add_argument("--refresh", action="store_true")
    ap.add_argument("--msc")
    ap.add_argument("--years", metavar="YYYY[-YYYY]", help="publication years (1990, 1970-1990, 1990-, -1990): honoured by "
                    "local, zbmath, arxiv and anon; every other live hit is filtered after the fact, and hits with no year are "
                    "dropped (a stderr line says how many)")
    ap.add_argument("--from", dest="date_from", metavar="YYYY-MM-DD", help="published on/after: arxiv (submittedDate), anon; "
                    "others by year only")
    ap.add_argument("--to", dest="date_to", metavar="YYYY-MM-DD", help="published on/before: arxiv (submittedDate), anon; "
                    "others by year only")
    ap.add_argument("--expand", action="store_true", help="local/all: also list graph neighbours of the top hits that are not in the "
                    "list (personalized PageRank on the entity graph, principia/graphwalk.py); the main list is unchanged")
    ap.add_argument("--recs", action="store_true")
    ap.add_argument("--cites", action="store_true")
    ap.add_argument("--snippets", action="store_true")
    ap.add_argument("--anon", action="store_true")
    ap.add_argument("--sources")
    ap.add_argument("--local-only", action="store_true")
    ap.add_argument("--sync", action="store_true")
    ap.add_argument("--crawl", action="store_true")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--no-notes", action="store_true")
    ap.add_argument("--problem")
    ap.add_argument("--repo")
    ap.add_argument("--owner")
    ap.add_argument("--ext")
    ap.add_argument("--show", metavar="SLUG", help="sc: print one result's README from the repo (cached)")
    ap.add_argument("--topic", help="ghrepo: repository topic")
    ap.add_argument("--lang", help="ghrepo: repository language (e.g. lean)")
    ap.add_argument("--status", help="ccc: formalised|in-progress|audit|none; md: substring of a status badge")
    ap.add_argument("--tag", help="md: substring of an area tag")
    ap.add_argument("--since", help="palomar: only entries from this date (YYYY-MM-DD)")
    ap.add_argument("--sort", choices=("cited", "date", "stars", "updated", "pagerank"),
                    help="cites/refs: cited (default) or date; ghrepo: stars or updated; corpus --refs/--cited-by: pagerank (default) or date")
    ap.add_argument("--agent")
    ap.add_argument("--brief", nargs="?", const=True,
                    help="one line per hit, no abstract (audit: the brief file)")
    ap.add_argument("--long", action="store_true", help="corpus: also top statements and the abstract")
    ap.add_argument("--fulltext", action="store_true", help="corpus: grep work/library/<key>/text.txt of the hits")
    ap.add_argument("--build-fts", action="store_true", help="corpus: build/refresh work/corpus/fts.sqlite (paper bodies + records, FTS5)")
    ap.add_argument("--fts-status", action="store_true", help="corpus: stored vs current index signature and whether a rebuild is due")
    ap.add_argument("--refs", metavar="ID", help="corpus: papers this key/doi/arxiv id cites, from the local graph (no network)")
    ap.add_argument("--cited-by", dest="cited_by", metavar="ID", help="corpus: papers citing this key/doi/arxiv id, from the local graph")
    ap.add_argument("--rebuild", action="store_true", help="corpus: refetch open-access full text into work/library (public clones), then build the index")
    ap.add_argument("--dry-run", action="store_true", help="corpus --rebuild: list what would be fetched")
    ap.add_argument("--slow", action="store_true")
    ap.add_argument("--only", metavar="A,B", help="sync: only these sources (fc,oam,sc,pa,ccc,md,atlas,reservoir,aac,stacks,corpus)")
    ap.add_argument("--skip", metavar="A,B", help="sync: leave these sources out")
    ap.add_argument("--big", action="store_true", help="sync: include the big sources (oam, stacks), one at a time")
    ap.add_argument("--rotate-big", action="store_true", help="sync: after the small ones, refresh only the stalest big source")
    ap.add_argument("--margin-gb", type=float, metavar="GB", help="sync: free disk kept beyond a source's peak (default 1, env PRINCIPIA_SYNC_MARGIN_GB)")
    ap.add_argument("--all", action="store_true", help="sync: every source (the default)")
    ap.add_argument("--full", action="store_true", help="sync: fc/oam fetch the full tarball instead of an incremental update")
    ap.add_argument("--deadline", type=float, metavar="SECONDS",
                    help="all: overall time limit; unfinished sources are skipped as timeout (default 60, --slow 240)")
    ap.add_argument("--short", action="store_true", help="~280-char abstract preview instead of the full abstract")
    ap.add_argument("--abstracts", action="store_true", help=argparse.SUPPRESS)  # old flag; full is now the default
    ap.add_argument("--no-enrich", action="store_true", help="do not look up missing abstracts by DOI/arXiv id")
    ap.add_argument("--kind", help="local: record kinds, comma list (work, statement, formal, internal)")
    ap.add_argument("--type", dest="subkind", help="local: subkinds, comma list (paper, preprint, lemma, decl, note, memo, ...)")
    ap.add_argument("--trust", help="local: trust levels, comma list (refereed, reviewed, lean-claimed, ai-written, internal, ...)")
    ap.add_argument("--source", dest="src_filter", metavar="A,B", help="local: only records from these sources (corpus, stacks, notes, work, ...)")
    ap.add_argument("--min-quality", type=float, metavar="Q", help="local: only records with quality >= Q (0..1; see docs/LIT-SEARCH.md)")
    ap.add_argument("--not-author", metavar="NAME", help="local (unified): skip records by this author (notes: the handle)")
    ap.add_argument("--before", metavar="DATE", help="local (unified): only records dated strictly before DATE (notes carry minutes: 'YYYY-MM-DD HH:MM')")
    ap.add_argument("--engine", choices=("unified", "old"), help="local/corpus: the unified index (default when built) or the old per-source path")
    ap.add_argument("--no-snapshot", action="store_true", help="local/corpus: never download the public index snapshot "
                    "on first use (PRINCIPIA_NO_SNAPSHOT=1)")
    a = ap.parse_args(av)
    if a.no_snapshot:
        flags.override("PRINCIPIA_NO_SNAPSHOT", "1")
    if a.engine:
        flags.override("PRINCIPIA_LIT_ENGINE", a.engine)
    if getattr(a, "full", False):
        flags.override("PRINCIPIA_SNAPSHOT_FULL", "1")
    global SLOW_FLAG
    SLOW_FLAG = a.slow or SLOW_FLAG
    del RATE_LIMITED[:]
    WAITED[0] = 0.0
    if slow() and a.source not in ("sources", "local", "cache", "audit"):
        print(f"lit: slow mode on (pacing x{SLOW_MULT:g}, >= {SLOW_MIN_GAP:g} s per host, up to 3 retries "
              f"on 429/503)", file=sys.stderr)
    if a.source == "sources":
        if a.md or a.json:
            from principia import litsrc
            from principia.litsrc import docs
            if a.md and a.write:
                print("docs/LIT-SEARCH.md " + ("updated" if docs.write() else "unchanged"))
            elif a.md:
                print(docs.table())
            else:
                print(json.dumps([dict(x.meta(), status=dataclasses.asdict(x.status())) for x in litsrc.all()],
                                 ensure_ascii=False))
            return 0
        for s in SOURCES:
            why = not_ready(s)
            print(f"{s:11s} {ready(s)}" + (f"  [{why[0]}: {why[1]}]" if why else ""))
        from principia import unified_export
        if unified_export.info_line():
            print(unified_export.info_line())
        return 0
    if a.source == "sync":
        from principia import lit_cover
        split = lambda v: [x for x in (v or "").split(",") if x]  # noqa: E731
        rc, res = lit_cover.sync_all(sys.modules[__name__], split(a.only) or None, split(a.skip), as_json=a.json,
                                    big=a.big, rotate_big=a.rotate_big, margin_gb=a.margin_gb)
        if a.json:
            print(json.dumps({"query": "", "source": "sync", "sources": [r["source"] for r in res.get("sources", [])],
                              "hits": [], "scanned": [r["source"] for r in res.get("sources", []) if r["ok"]],
                              "not_scanned": [{"source": r["source"], "reason": r["message"], "fix": f"./p lit sync --only {r['source']}"}
                                              for r in res.get("sources", []) if not r["ok"]],
                              "stale": [], "sync": res}, ensure_ascii=False))
        return rc
    if a.crawl:
        if a.source != "pa":
            print("lit: --crawl applies to the pa source only", file=sys.stderr)
            return 2
        try:
            pa_crawl(a.limit, say=lambda m: print(m, flush=True))
        except Unavailable as e:
            print(str(e))
            return 1
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            print(f"pa: network error {getattr(e, 'reason', e)}", file=sys.stderr)
            return 1
        return 0
    if a.sync:
        if a.source == "pa":
            try:
                rows = pa_sync()
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"pa: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print(f"pa: indexed {len(rows)} pages from {PA}/sitemap.xml")
            return 0
        if a.source == "ccc":
            try:
                rows = ccc_sync()
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"ccc: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print(f"ccc: indexed {len(rows)} papers from {CCC}/")
            return 0
        if a.source == "stacks":
            try:
                cards, allc = stacks_sync(say=lambda m: print(m, flush=True))
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError, tarfile.TarError) as e:
                print(f"stacks: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print(f"stacks: {len(cards)} cards committed ({sum(1 for c in cards if c.get('lean'))} formalized) of {len(allc)} tags -> {STACKS_CARDS}")
            return 0
        if a.source == "aac":
            try:
                cards = aac_sync(say=lambda m: print(m, flush=True))
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"aac: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print("aac: " + ", ".join(f"{k} {v}" for k, v in sorted(Counter_kinds(cards).items())))
            return 0
        if a.source == "sc":
            try:
                recs, changed = sc_sync(force=a.refresh, say=lambda m: print(m, flush=True))
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"sc: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print(f"sc: {len(recs)} entries from {SC_GH}/blob/main/CONTENTS.md" + ("" if changed else " (unchanged)"))
            return 0
        if a.source == "atlas":
            from principia import atlas
            try:
                tag, nbytes, changed = atlas.sync(say=lambda m: print(m, flush=True), force=a.refresh)
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"atlas: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print(f"atlas: {tag}, {len(atlas.load()['rows'])} statements" + ("" if changed else " (unchanged)"))
            return 0
        if a.source == "rst":
            from principia import rstation
            try:
                res = rstation.sync(say=lambda m: print(m, flush=True))
            except (Unavailable, ValueError) as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"rst: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print("rst: " + rstation.describe(res))
            return 0
        if a.source == "md":
            try:
                recs, st = md_sync(refresh_all=a.refresh, limit=a.limit, say=lambda m: print(m, flush=True))
            except Unavailable as e:
                print(str(e))
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"md: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            print(f"md: indexed {len(recs)} results from {MD}/sitemap.xml ({st['fetched']} fetched, {st['failed']} failed)")
            return 0
        if a.source not in ("fc", "oam", "fm"):
            print("lit: --sync applies to the fc, oam, fm, pa, ccc, md, rst, atlas, sc, aac and stacks sources only", file=sys.stderr)
            return 2
        from principia import lit_cover
        need = lit_cover.disk_refusal(a.source)
        msg = need or {"fc": fc_sync, "oam": oam_sync, "fm": fm_sync}[a.source]()
        print(msg)
        return 1 if ("refusing" in msg or "aborted" in msg or "failed" in msg or "not found" in msg) else 0
    if a.source == "audit":
        return audit_main(a.agent, a.brief if isinstance(a.brief, str) else None)
    if a.fts_status:
        from principia import corpus
        return corpus.fts_status_main()
    if a.build_fts:
        from principia import corpus
        return corpus.build_fts()
    if a.source == "corpus" and (a.refs or a.cited_by or a.rebuild):
        from principia import corpus
        if a.rebuild:
            return corpus.rebuild(a.dry_run, a.limit or 0)
        return corpus.run_hops(a.refs or a.cited_by, "refs" if a.refs else "cited-by",
                               a.sort if a.sort in ("pagerank", "date") else "pagerank", a.n if a.n != 8 else 20,
                               bool(getattr(a, "json", False)))
    q = " ".join(a.query).strip()
    if a.source == "anon" and a.limit:
        a.n = a.limit
    if a.show:
        if a.source == "anon":
            try:
                print(anon_show(a.show, refresh=a.refresh))
            except Unavailable as e:
                print(str(e), file=sys.stderr)
                return 1
            except urllib.error.HTTPError as e:
                print(f"anon: HTTP {e.code} {e.reason}", file=sys.stderr)
                e.close()
                return 1
            except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
                print(f"anon: network error {getattr(e, 'reason', e)}", file=sys.stderr)
                return 1
            return 0
        if a.source != "sc":
            print("lit: --show applies to the sc and anon sources only", file=sys.stderr)
            return 2
        try:
            print(sc_show(a.show, refresh=a.refresh))
        except Unavailable as e:
            print(str(e), file=sys.stderr)
            return 1
        except (urllib.error.URLError, socket.timeout, TimeoutError, ConnectionError) as e:
            print(f"sc: network error {getattr(e, 'reason', e)}", file=sys.stderr)
            return 1
        return 0
    if not q and not (a.source in ("ccc", "md", "sc", "aac", "stacks") and (a.status or (a.source == "md" and a.tag))) and not (a.source == "palomar" and (a.msc or a.repo)) and not (a.source == "anon" and (a.msc or a.date_from or a.date_to)):
        print("usage: principia lit <source>|all <query> [--n N] [--json]  (principia lit --help)", file=sys.stderr)
        return 2
    opts = {k: getattr(a, k) for k in OPT_KEYS}
    try:
        win = year_window(opts)
    except ValueError as e:
        print(f"lit: {e}", file=sys.stderr)
        return 2
    year_drop = {}

    def by_year(source, items):
        """Post-hoc year filter of one live source's hits (the source's own filter, where it has one, ran first)."""
        kept, outside, undated = filter_years(items, win)
        if outside or undated:
            year_drop[source] = (outside, undated)
        return kept
    cmode = "fulltext" if a.fulltext else "long" if a.long else "brief" if a.brief else ""
    opts["_mode"] = cmode
    notes, skipped = [], []
    hidden_out, hid_lines, local_n = {}, [], 0
    ran, failed, scope, timings = {}, [], "single", {}
    if a.source != "all":
        log_query(a.source, q)
    if a.source == "cache":
        hits = cache_search(q, a.n)
        ran, scope = {}, "cache"
    elif a.source == "local" and unified_engine():
        scope = "local"
        hits, ran, lhid, uhint = unified_local(q, a)
        if lhid:
            hidden_out["local"] = lhid
            hid_lines.append(hidden_line(lhid, (uhint + "; " if uhint else "") + "filters: --kind/--type/--trust/--source or --n N"))
    elif a.source == "local":
        scope = "local"
        OFFLINE[0] = True
        try:
            hits, ran, failed, lhid = local_all(q, a, opts, cmode, timings)
        finally:
            OFFLINE[0] = False
        if lhid:
            hidden_out["local"] = lhid
            hid_lines.append(hidden_line(lhid, f"lit <src> {q!r} or --n N"))
    elif a.source == "all":
        scope = "all"
        lgroups = {}
        uni = unified_engine()
        if uni:  # one ranked local list from the unified index (corpus included)
            lrows, uran, lhid, _uh = unified_local(q, argparse.Namespace(**dict(vars(a), n=5)))
        else:
            for h in local_search(q, 40, no_notes=a.no_notes, offline=a.local_only):
                lgroups.setdefault(h["corpus"], []).append(h)
            lrows, lhid = fair_select(lgroups, 5, q)
        corpus_hits = []
        if uni:
            pass
        elif not a.sources or "corpus" in a.sources.split(","):
            r = litsrc_dispatch().run_one("corpus", q, 3, {"_mode": cmode})
            timings["corpus"] = r.elapsed
            if r.answered():
                corpus_hits = r.items
            else:
                skipped.append({"source": "corpus", "code": "not-cached", "text": "corpus index not built"})
        local_hits = corpus_hits + lrows + cache_search(q, min(a.n, 5))
        local_n = len(local_hits)
        if lhid:
            hidden_out["local"] = lhid
            hid_lines.append(hidden_line({f"{k}": v for k, v in lhid.items()}, f"lit local {q!r}", "more (local)"))
        srcs = [x for x in a.sources.split(",") if x != "corpus"] if a.sources else (
            ALL_DEFAULT + [s for s in ALL_KEYED if key_for(s)]
            + ["fc", "oam", "fm", "hex", "rst", "tc", "axiom", "ghrepo", "palomar", "lts", "sc", "aac", "stacks"]  # fc/oam: local clone if present, else one gh call each
            + (["reservoir"] if reservoir_index(load=False) else []) + (["pa"] if pa_index(load=False) else [])
            + (["ccc"] if ccc_index(load=False) else []) + (["md"] if md_index(load=False) else []))
        if not a.sources and lean_intent(q):  # a Lean-declaration query: the Lean search engines join the fan-out
            srcs += [s for s in LEAN_LIVE if s not in srcs]
        if not a.sources:
            skipped += [{"source": s, "code": "no-key", "text": REASONS["no-key"]} for s in ALL_KEYED if not key_for(s)]
            skipped += [{"source": s, "code": "not-cached", "text": f"index not cached: run lit {s} "
                         + ("once" if s == "reservoir" else "--sync")}
                        for s, ok in (("reservoir", reservoir_index(load=False)), ("pa", pa_index(load=False)),
                                      ("ccc", ccc_index(load=False)), ("md", md_index(load=False)))
                        if not ok]
        bad = [s for s in srcs if s not in SOURCES]
        if bad:
            print(f"lit: unknown source(s) {bad}", file=sys.stderr)
            return 2
        per = max(3, a.n // 2 + 1)
        lists = {}

        def opts_for(s):
            o = dict(opts)
            if s != "zbmath":
                o.pop("msc", None)
            return o

        if a.local_only:
            srcs = []
        deadline = a.deadline if a.deadline is not None else (240.0 if slow() else 60.0)
        t0 = time.monotonic()
        for r in litsrc_dispatch().run_many(srcs, q, per, opts_for, a.refresh, deadline):  # in srcs order
            timings[r.source] = r.elapsed
            if r.answered():
                lists[r.source] = by_year(r.source, r.items) if win else r.items
            else:
                skipped.append(r.entry())
                notes.append(f"{r.source}: {r.reason}")
        summary = fan_summary(srcs, skipped, time.monotonic() - t0)
        if srcs:
            print(summary["line"], file=sys.stderr)
        have = {dedupe_key(h) for h in local_hits if h["source"].startswith("CACHE")}
        groups = {s: [h for h in lists[s] if dedupe_key(h) not in have] for s in srcs if s in lists}
        m = _Merger()
        remote, rhid = fair_select(groups, a.n, q, add=m.add)
        remote = m.out
        if rhid:
            hidden_out["remote"] = rhid
            hid_lines.append(hidden_line(rhid, f"lit <src> {q!r} or --n N"))
        if uni:  # live hits re-scored with the unified index's statistics: local + live form one ranked list
            from principia import unified
            hits = unified.merge_live(q, local_hits, remote)
            local_n = 0
            ran = dict(uran)
        else:
            hits = local_hits + remote
            ran = {g: len(lgroups.get(g, [])) for g in local_ran_groups(a.no_notes)}
        if not uni and not any(e["source"] == "corpus" for e in skipped) and (not a.sources or "corpus" in a.sources.split(",")):
            ran["corpus"] = len(corpus_hits)
        for s_, l_ in lists.items():
            ran[s_] = ran.get(s_, 0) + len(l_)
        failed = skipped
        log_query("all", q, shown=dict(src_counts(remote), **{"local:" + k: v for k, v in
                  src_counts_corpus(local_hits).items()}),
                  hidden=dict(rhid, **{"local:" + k: v for k, v in hidden_out.get("local", {}).items()}))
    else:
        if a.source not in SOURCES:
            print(f"lit: unknown source {a.source!r}; one of: all, local, cache, sources, {', '.join(SOURCES)}",
                  file=sys.stderr)
            return 2
        r = litsrc_dispatch().run_one(a.source, q, a.n, opts, a.refresh)  # never raises
        if slow():
            print(f"lit: slow mode waited {WAITED[0]:.0f} s in total", file=sys.stderr)
        if not r.answered():
            e = r.exc
            if isinstance(e, urllib.error.HTTPError):
                print(f"{a.source}: HTTP {e.code} {e.reason}"
                      + (" (rate-limited: retry with --slow)" if e.code == 429 and not slow() else ""), file=sys.stderr)
            elif isinstance(e, urllib.error.URLError):
                print(f"{a.source}: network error {e.reason}", file=sys.stderr)
            elif isinstance(e, Unavailable):
                print(f"{e}  [skipped: {a.source} ({r.reason})]", file=sys.stderr)
            else:
                print(f"{a.source}: {type(e).__name__}: {e}  [skipped: {a.source} ({r.reason})]", file=sys.stderr)
            return _fail_footer(a, q, r.entry(), r.elapsed)
        hits = (by_year(a.source, r.items) if win else r.items)[:a.n]
        ran = {a.source: len(hits)}
        timings[a.source] = r.elapsed
    if a.source == "all" and slow():
        print(f"lit: slow mode waited {WAITED[0]:.0f} s in total", file=sys.stderr)
    if year_drop:
        out_n = sum(o for o, _ in year_drop.values())
        und = {k: u for k, (_, u) in year_drop.items() if u}
        notes.append(f"--years/--from/--to {window_text(win)}: dropped {out_n} live hits outside the window"
                     + (f" and {sum(und.values())} without a year ({', '.join(und)})" if und else ""))
        print("lit: " + notes[-1], file=sys.stderr)
        for src_, (_, u_) in sorted(year_drop.items()):
            if u_:  # this source cannot say when a hit is from: warn once per source
                print(f"lit: {src_}: has no per-hit year; {u_} hit(s) dropped by the year window", file=sys.stderr)
    if win and a.source in ("cache",):
        print(f"lit: --years does not apply to the {a.source} source", file=sys.stderr)
    if not a.no_enrich and a.source not in ("local", "cache") and not (a.brief and not a.json):
        enrich(hits, refresh=a.refresh)
    from principia import lit_cover
    cov = lit_cover.coverage(sys.modules[__name__], lit_cover.records(ran, failed, timings), scope) if a.source != "cache" else \
        {"scanned": [{"source": "cache", "hits": len(hits)}], "not_scanned": [], "stale": []}
    cards = concept_cards(q) if a.source in ("local", "corpus", "all") and unified_engine() else []
    expanded = None
    if a.expand and a.source in ("local", "all"):
        expanded = expand_hits(hits, q)
    if a.json:
        print(json.dumps({"query": q, "source": a.source, "sources": [r["source"] for r in cov["scanned"]],
                          "hits": [lit_cover.norm_hit(h) | ({"related": h["related"]} if "related" in h else {}) for h in hits],
                          "notes": notes, "hidden": hidden_out}
                         | ({"related": expanded["related"]} if expanded else {})
                         | ({"concepts": cards} if cards else {})
                         | cov | ({"skipped": skipped, "summary": summary} if a.source == "all" else {})
                         | ({"experiments_active": flags.active_experiments()} if flags.active_experiments() else {}),
                         ensure_ascii=False))
    else:
        if cards:
            from principia import concepts
            print("\n".join(concepts.card_lines(cards)))
        for i, h in enumerate(hits):
            if i == local_n and a.source == "all" and hid_lines and hidden_out.get("local"):
                print(hid_lines[0])
            print((f"#{i + 1} " if expanded else "") + (fmt(h) if a.brief else fmt_full(h, not a.short)))
        if expanded:
            from principia import graphwalk
            print("\n".join(graphwalk.format_related(hits, expanded)))
        if a.source == "all" and hidden_out.get("local") and local_n >= len(hits):
            print(hid_lines[0])
        if a.source == "all" and hidden_out.get("remote"):
            print(hid_lines[-1])
        if not hits:
            print("(no hits)")
        if skipped:
            print(skipped_line(skipped))
        if a.source == "local" and hidden_out.get("local") and hid_lines:
            print(hid_lines[0])
        if a.source != "cache":
            print("\n".join(lit_cover.footer_lines(cov, brief=bool(a.brief), hide={e["source"] for e in skipped})))
        hint = long_query_hint(q, a.source)
        if hint:
            print(hint)
    return 0
