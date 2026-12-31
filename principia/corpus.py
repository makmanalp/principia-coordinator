"""corpus: ranked local search over the prior-art index work/corpus/INDEX.jsonl (local-only, may be missing).

usage: principia lit corpus "<query>" [--n N] [--brief|--long] [--fulltext] [--json]
       principia prior <note-id | "free text"> [--n N] [--no-refresh] [--json] [--lit-only]
       principia prior --sweep [--since ISO|--since-last] [--min-score S] [--authors all|others|mali] [--out FILE]
       (the sweep lives in principia/prior_sweep.py; procedure in docs/PRIOR-SWEEP.md)

`lit corpus --build-fts` builds work/corpus/fts.sqlite (SQLite FTS5: records + paper-body chunks, local only;
principia/corpus_fts.py); with it, `lit corpus` and `prior` rank by FTS5 bm25 (title 3, statements 1.5, abstract 1, best
body chunk 0.5) and show the best body chunk as the snippet (kind "text"); without it, the pure-Python path below.
`lit corpus`: BM25 over title (x3), abstract and statements (x1.5), a phrase boost, a bonus when the best
match is a numbered statement (Theorem/Lemma/...). Each hit: citation, year, refereed flag, id/link, and the
best matching statement or abstract snippet. --brief one line, --long also abstract + top statements.
--fulltext greps work/library/<key>/text.txt of the shown hits (gitignored) and shows matching lines.
`prior`: pulls a note (cached/API) or takes free text, extracts claim sentences (numbers, theorem/lemma/
"we prove"/equivalent) and constants (decimals with 4+ digits, integers with 5+ digits), ranks corpus papers
and says why each matched ("constant 0.96590 ~ 0.9659066 in Thm D"). Constants match to the stated digits
(rounding or truncation). It only ranks; read the paper before saying "known".
Index missing: one line `corpus index not built (see work/corpus/README.md)`; the source counts as skipped.

Autobuild: if work/corpus/fts.sqlite is missing or its content signature (index, cards, library) differs, the first `lit corpus` / `prior` builds it
(notice on stderr; PRINCIPIA_CORPUS_AUTOBUILD=0 turns it off). In a worktree whose own checkout lacks INDEX.jsonl the main
checkout's corpus dir and library are used (git common dir); PRINCIPIA_CORPUS_INDEX overrides.
No INDEX.jsonl at all (public clone): the public table work/corpus/index_public.jsonl is searched instead (abstract +
citation, no statements), with a one-line notice.
Ranking: text match dominates; PageRank (work/corpus/papers.tsv, in-corpus citation graph) is the tie-break and a small
boost: score * (1 + PR_BOOST * sqrt(pr / max_pr)), PR_BOOST = 0.1 (the top paper gains 10%). Hits show `pr=`.
Citation hops without network: `lit corpus --refs <key|doi|arxiv>` / `--cited-by <...> [--sort pagerank|date] [--n N]`
(work/corpus/graph.tsv). `lit corpus --rebuild [--dry-run] [--limit N]`: public clones refetch open-access full text
(access pdf:oa / pdf:arxiv / pdf:zenodo) into work/library (local only), then build the FTS index.
"""
import atexit
import bisect
import functools
import json
import math
import os
import re
import sqlite3
import subprocess
import sys
from pathlib import Path

from principia import flags, paths

MISSING = "corpus index not built (see work/corpus/README.md)"
STOP = set("a an and are as at be by for from has have in is it its of on or that the this to was we with which "
           "let any all not no if then there these those than such can may also into over under".split())
_CACHE = {}
PR_BOOST = 0.1
_NOTED = set()


class Missing(Exception):
    """No index to search (neither INDEX.jsonl nor the public table): callers print it and count the source as skipped."""


def index_path():
    """$PRINCIPIA_CORPUS_INDEX, else this checkout's INDEX.jsonl, else the data root's (a sparse worktree)."""
    return paths.data_path("index", quiet=True)


def corpus_file(name):
    """A table next to the index (papers.tsv, graph.tsv, index_public.jsonl); falls back to the data root."""
    p = index_path().with_name(name)
    if not p.is_file() and not flags.get("PRINCIPIA_CORPUS_INDEX"):
        d = paths.data_root() / "work" / "corpus" / name
        if d.is_file():
            return d
    return p


def library_dir():
    """$PRINCIPIA_CORPUS_LIBRARY, else the data root's work/library (the texts are gitignored: a worktree has none)."""
    return paths.data_path("library", quiet=True)


def tokens(text):
    """Search terms of a text: lowercase words and decimals, stop words dropped, a plural -s folded (cached)."""
    return list(_tokens(text or ""))


@functools.lru_cache(maxsize=None)  # statements are re-tokenised for every query claim; a sweep runs hundreds
def _tokens(text):
    out = []
    for w in re.findall(r"[a-z0-9]+(?:\.[0-9]+)?", (text or "").lower()):
        if w in STOP or len(w) < 2 and not w.isdigit():
            continue
        if len(w) > 3 and w.endswith("s") and not w.endswith("ss") and not w[-2].isdigit():
            w = w[:-1]
        out.append(w)
    return tuple(out)


def _stmt_label(s):
    k = {"Theorem": "Thm", "Proposition": "Prop", "Lemma": "Lem", "Corollary": "Cor", "Conjecture": "Conj"}.get(s.get("kind"), s.get("kind") or "")
    return f"{k} {s.get('num') or ''}".strip()


def note(msg):
    """One-line stderr notice, once per process per message."""
    if msg not in _NOTED:
        _NOTED.add(msg)
        print(msg, file=sys.stderr)


def papers():
    """papers.tsv as {key: row dict} (pagerank as float), cached by mtime; {} when absent."""
    p = corpus_file("papers.tsv")
    if not p.is_file():
        return {}
    key = (str(p), p.stat().st_mtime_ns)
    if _CACHE.get("pkey") != key:
        rows = {}
        with open(p, encoding="utf-8") as f:
            head = f.readline().rstrip("\n").split("\t")
            for line in f:
                row = dict(zip(head, line.rstrip("\n").split("\t")))
                try:
                    row["pagerank"] = float(row.get("pagerank") or 0)
                except ValueError:
                    row["pagerank"] = 0.0
                if row.get("key"):
                    rows[row["key"]] = row
        _CACHE.update(pkey=key, papers=rows, prmax=max([r["pagerank"] for r in rows.values()] or [0]) or 1.0)
    return _CACHE["papers"]


def pagerank(r):
    """In-corpus PageRank of a record (papers.tsv), 0.0 when the paper is not in the table."""
    return (papers().get(r.get("key")) or {}).get("pagerank", 0.0)


def tier(r):
    """Evidence tier A/B/C/D from papers.tsv ('' when the table has none)."""
    return (papers().get(r.get("key")) or {}).get("tier", "")


def claims_full_proof(r):
    return (papers().get(r.get("key")) or {}).get("claims_full_proof") == "True"


def boosted(score, r):
    """Text score times a small PageRank boost: 1 + PR_BOOST * sqrt(pr / max_pr)."""
    pr = pagerank(r)
    return score * (1 + PR_BOOST * math.sqrt(pr / _CACHE["prmax"])) if pr else score


def _by_key(idx):
    """{corpus key: record} of an Index, built once and kept on it. A function, not a method: tests pass small
    stand-ins for Index that have only .recs."""
    bykey = getattr(idx, "_bykey", None)
    if bykey is None:
        bykey = idx._bykey = {r.get("key"): r for r in idx.recs}
    return bykey


class Index:
    """The pure-Python BM25 index over corpus records, plus the per-record memos the FTS path and prior() share.
    Records are identified by object identity (id(r)): callers pass back the dicts in self.recs, never copies."""

    def __init__(self, recs):
        self.recs = recs
        self.docs, df = [], {}
        for r in recs:
            title = tokens(r.get("citation"))
            ab = tokens(r.get("abstract"))
            st = [tokens(s.get("text")) for s in r.get("statements") or []]
            tf = {}
            for w in title:
                tf[w] = tf.get(w, 0) + 3.0
            for w in ab:
                tf[w] = tf.get(w, 0) + 1.0
            for ts in st:
                for w in ts:
                    tf[w] = tf.get(w, 0) + 1.5
            ln = len(title) * 3 + len(ab) + sum(map(len, st)) * 1.5
            self.docs.append((tf, ln, set(w for ts in st for w in ts), set(ab) | set(title)))
            for w in tf:
                df[w] = df.get(w, 0) + 1
        self.df, self.N = df, max(len(recs), 1)
        self.avg = sum(d[1] for d in self.docs) / self.N or 1.0
        self._idf, self._pre, self._pool = {}, {}, {}

    def idf(self, w):
        v = self._idf.get(w)
        if v is None:
            n = self.df.get(w, 0)
            v = self._idf[w] = math.log(1 + (self.N - n + 0.5) / (n + 0.5))
        return v

    def pos(self, r):
        """Position of record r in self.recs (by identity)."""
        if not hasattr(self, "_pos"):
            self._pos = {id(x): i for i, x in enumerate(self.recs)}
        return self._pos[id(r)]

    def pool(self, r):
        """(where, number-string) pairs of a record, built once."""
        p = self._pool.get(id(r))
        if p is None:
            p = []
            for s in r.get("statements") or []:
                p += [(_stmt_label(s), m.group(1)) for m in num_iter(s.get("text") or "")]
            p += [("abstract", m.group(1)) for m in num_iter(r.get("abstract") or "")]
            p += [("constants list", c) for c in r.get("constants") or []]
            p = self._pool[id(r)] = [(w, v, v.strip(".")) for w, v in p]
        return p

    def const_matches(self, consts):
        """[(record, constant, where, value)] for every record whose pool holds a number equal to one of consts
        (num_match; the first pool entry per record and constant), in record order, then constant order.
        Same answer as scanning every record's pool for every constant, but through a sorted-float index built once
        (a sweep used to spend half its time in that scan)."""
        if not hasattr(self, "_cix"):
            ints, decs = {}, []
            for ri, r in enumerate(self.recs):
                for pi, (where, v, vs) in enumerate(self.pool(r)):
                    if "." in vs:
                        try:
                            decs.append((float(vs), ri, pi))
                        except ValueError:
                            pass
                    else:
                        ints.setdefault(vs, []).append((ri, pi))
            decs.sort()
            self._cix = (ints, decs, [d[0] for d in decs])
        ints, decs, keys = self._cix
        found = {}
        for ci, c in enumerate(consts):
            if "." in c:
                try:
                    x = float(c)
                except ValueError:
                    continue
                lo, hi = bisect.bisect_left(keys, x - 1.0011e-3), bisect.bisect_right(keys, x + 1.0011e-3)
                cand = [(ri, pi) for _, ri, pi in decs[lo:hi] if num_match(c, self.pool(self.recs[ri])[pi][2])]
            else:
                cand = ints.get(c.strip("."), [])
            for ri, pi in cand:
                k = (ri, ci)
                if k not in found or pi < found[k]:
                    found[k] = pi
        out = []
        for (ri, ci), pi in sorted(found.items()):
            r = self.recs[ri]
            where, v, _ = self.pool(r)[pi]
            out.append((r, consts[ci], where, v))
        return out

    def pre(self, r):
        """Per-record data that does not depend on the query, built once: snippet candidates with their token
        sets, and the lowercased whitespace-normalised phrase haystack (a sweep scores hundreds of notes)."""
        p = self._pre.get(id(r))
        if p is None:
            cands = [(_stmt_label(s), s.get("text") or "", 1.25) for s in r.get("statements") or []]
            cands += [("abstract", x, 1.0) for x in re.split(r"(?<=[.!?])\s+", r.get("abstract") or "") if x]
            cands = [(lb, tx, w, frozenset(tokens(tx)), tx.lower()) for lb, tx, w in cands]
            low = " ".join(((r.get("citation") or "") + " | " + (r.get("abstract") or "") + " | "
                            + " | ".join(x.get("text") or "" for x in r.get("statements") or [])).lower().split())
            p = self._pre[id(r)] = (cands, low)
        return p

    def best_snippet(self, r, qt, phrase):
        """(score, label, text) of the statement or abstract sentence matching the most (idf-weighted) query terms."""
        best = (0.0, "", "")
        for label, text, w, tt, low in self.pre(r)[0]:
            sc = sum(self.idf(t) for t in qt if t in tt) * w
            if phrase and phrase in low:
                sc += 3
            if sc > best[0]:
                best = (sc, label, text)
        return best

    def search_fts(self, f, qt, phrase, n):
        """FTS5 path: bm25 over title (3) / abstract (1) / statements (1.5) plus the best body chunk at weight 0.5."""
        from principia import corpus_fts as cf
        rare = sorted(qt, key=lambda t: -self.idf(t))
        res = f.search(qt, qt if phrase else None, body_terms=rare)
        bykey = _by_key(self)
        pre = []
        for key, d in res.items():
            r = bykey.get(key)
            if r is None:
                continue
            s = d["rec"] + cf.W_BODY * d["body"]
            if d["phrase"]:
                s += 0.5 * d["rec"] + 2
            if phrase and phrase in " ".join(d["chunk"].lower().split()):
                s += 1.5
            pre.append((s, r, d))
        pre.sort(key=lambda x: (-boosted(x[0], x[1]), -pagerank(x[1])))
        scored = []
        for s, r, d in pre[:max(3 * n, 12)]:
            ssc, label, text = self.best_snippet(r, qt, phrase)
            if label and label != "abstract":
                s += 0.4 * ssc
            elif d["chunk"]:
                label, text = "text", d["chunk"]
            scored.append((boosted(s, r), r, label, text))
        scored.sort(key=lambda x: (-x[0], -pagerank(x[1])))
        return scored[:n]

    def search(self, q, n=8):
        """[(score, record, snippet label, snippet text)] best first: FTS5 when fts.sqlite is usable, else BM25 here
        (k1 1.4, b 0.6) with a phrase boost and a bonus for a numbered-statement hit."""
        qt = [t for t in dict.fromkeys(tokens(q))]
        phrase = " ".join(q.lower().split()) if len(qt) > 1 else ""
        if not qt:
            return []
        f = _fts()
        if f is not None:
            return self.search_fts(f, qt, phrase, n)
        k1, b = 1.4, 0.6
        scored = []
        for r, (tf, ln, stw, abw) in zip(self.recs, self.docs):
            s = 0.0
            for t in qt:
                f = tf.get(t)
                if f:
                    s += self.idf(t) * f * (k1 + 1) / (f + k1 * (1 - b + b * ln / self.avg))
            if s <= 0:
                continue
            if phrase:
                if phrase in self.pre(r)[1]:
                    s *= 1.5
                    s += 2 + (2 if phrase in (r.get("citation") or "").lower() else 0)
            ssc, label, text = self.best_snippet(r, qt, phrase)
            if label != "abstract" and label:
                s += 0.4 * ssc  # bonus for a statement hit
            scored.append((boosted(s, r), r, label, text))
        scored.sort(key=lambda x: (-x[0], -pagerank(x[1])))
        return scored[:n]


def fts_path():
    """The corpus body index: $PRINCIPIA_CORPUS_FTS, else next to the index. In a worktree without its own, the data root's
    is used while its signature still matches this checkout's index, cards and library (same data, no rebuild);
    when they differ (edited INDEX.jsonl) the worktree builds its own."""
    from principia import corpus_fts
    own = corpus_fts.fts_path(source_path() or index_path())
    if flags.get("PRINCIPIA_CORPUS_FTS") or flags.get("PRINCIPIA_CORPUS_INDEX") or own.is_file() or paths.data_root().resolve() == paths.ROOT.resolve():
        return own
    shared = paths.data_path("fts", quiet=True)
    if "fts_shared" not in _CACHE or _CACHE["fts_shared"][0] != str(shared):
        ok = shared.is_file() and corpus_fts.stored_signature(shared) == current_signature()
        _CACHE["fts_shared"] = (str(shared), ok)
    return shared if _CACHE["fts_shared"][1] else own


def current_signature():
    """Content signature of what fts.sqlite is built from (index, library, cards); a change makes a rebuild due."""
    from principia import cards, corpus_fts
    return corpus_fts.signature(source_path() or index_path(), library_dir(), cards.cards_path())


def fts_status():
    """-> (stored dict|None, current dict, due bool)."""
    from principia import corpus_fts
    cur = current_signature()
    st = corpus_fts.stored_signature(fts_path())
    return st, cur, st != cur


def _fts():
    """Open FTS5 database or None (missing: the pure-Python BM25 below is the fallback). Builds it first when it is
    missing or its content signature (index, cards, library) differs (not in public-table mode: no body text)."""
    p = fts_path()
    ip = index_path()
    if ip.is_file() and flags.get("PRINCIPIA_CORPUS_AUTOBUILD"):
        key = (str(p), p.stat().st_mtime_ns if p.is_file() else None)
        if _CACHE.get("sigkey") != key or not p.is_file():
            st, cur, due = fts_status()
            if due and paths.under_shared_data(p):  # never rewrite the main checkout's index from a worktree
                note(f"corpus: {p} differs from this checkout's index/cards/library; not rebuilding it from a worktree")
            elif due:
                note(f"corpus: building {p.name} (missing or index/cards/library changed), about 15 s once ...")
                try:
                    if build_fts(quiet=True, autobuild=True) == 0 and p.is_file():
                        key = (str(p), p.stat().st_mtime_ns)
                except Exception as e:  # noqa: BLE001
                    note(f"corpus: autobuild failed ({type(e).__name__}: {e}); using the plain index")
            _CACHE["sigkey"] = key
    if not p.is_file():
        return None
    key = (str(p), p.stat().st_mtime_ns)
    if _CACHE.get("fkey") != key:
        from principia import corpus_fts
        try:
            if _CACHE.get("fts"):
                _CACHE["fts"].close()
            _CACHE.update(fkey=key, fts=corpus_fts.Fts(p))
            atexit.register(_close_cached_fts)
        except Exception:  # noqa: BLE001
            _CACHE.update(fkey=key, fts=None)
    return _CACHE.get("fts")


def _close_cached_fts():
    f = _CACHE.get("fts")
    if f:
        f.close()


def source_path():
    """INDEX.jsonl, else the public table when only that exists (None when neither)."""
    p = index_path()
    if p.is_file():
        return p
    q = corpus_file("index_public.jsonl")
    return q if q.is_file() else None


def lib_key(r):
    """Library folder name of a paper (the scheme work/corpus/ingest.py uses)."""
    if r.get("library_key"):
        return r["library_key"]
    ids = r.get("ids") or {}
    if ids.get("arxiv"):
        return "arxiv-" + re.sub(r"v\d+$", "", ids["arxiv"]).replace("/", "_")
    return "oa-" + re.sub(r"[^a-z0-9]+", "-", (r.get("key") or "").lower()).strip("-")


def _enrich(r):
    """Public-table records have no library_key: add it where the library holds the text."""
    if not r.get("library_key") and (library_dir() / lib_key(r) / "text.txt").is_file():
        r["library_key"] = lib_key(r)
        r["fulltext"] = "y"
    return r


AUTOBUILD_WAIT = 2.0  # seconds an autobuild waits on a busy lock when an old index exists (tests shorten it)


def build_fts(quiet=False, autobuild=False):
    """Build under a lock. Autobuild callers wait ~2 s for a busy lock when an old db exists (then use it), else
    up to 120 s; explicit callers always wait up to 120 s."""
    from principia import corpus_fts
    p = source_path()
    if p is None:
        print(MISSING, file=sys.stderr)
        return 1
    out = fts_path()
    wait = AUTOBUILD_WAIT if autobuild and out.is_file() else 120.0
    try:
        corpus_fts.build_locked(p, library_dir(), out, current_signature(), log=(lambda *_: None) if quiet else print,
                                enrich=_enrich if p != index_path() else None, wait=wait)
    except corpus_fts.LockBusy:
        if out.is_file():
            note("corpus: index rebuild in progress; using previous index")
            return 0
        print("corpus: index rebuild did not finish in time", file=sys.stderr)
        return 1
    _CACHE.pop("fkey", None)
    return 0


def fts_status_main():
    st, cur, due = fts_status()
    for part in ("index", "cards", "library"):
        a = (st or {}).get(part)
        print(f"{part:8} stored={(a or '-')[:12]} current={cur[part][:12]} {'ok' if a == cur[part] else 'DIFFERS'}")
    print(f"fts: {fts_path()} {'present' if fts_path().is_file() else 'missing'}; rebuild {'due' if due else 'not due'}")
    return 0


def load():
    """The Index over INDEX.jsonl (LaTeX statements overlaid) or the public table, cached until either file changes.
    Also loads papers.tsv, which boosted() needs. Raises Missing when there is no index."""
    p = source_path()
    if p is None:
        raise Missing(MISSING)
    public = p != index_path()
    if public:
        note("corpus: INDEX.jsonl not found; searching index_public.jsonl (abstract + citation, no theorem statements)."
             " `lit corpus --rebuild` fetches open-access full text.")
    from principia import latex_stmts as _ls

    sp = _ls.store_path(p)
    key = (str(p), p.stat().st_mtime_ns, sp.stat().st_mtime_ns if sp and sp.is_file() else 0)
    if _CACHE.get("key") != key:
        recs = []
        with open(p, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line:
                    try:
                        recs.append(json.loads(line))
                    except ValueError:
                        pass
        if not public:  # LaTeX statements (latex_statements.jsonl) replace the regex ones; every other statement is tagged pdf-regex
            from principia import latex_stmts

            recs = list(latex_stmts.overlay(recs, latex_stmts.store_path(p)))
        _CACHE.update(key=key, idx=Index(recs))
    papers()
    _CACHE.setdefault("prmax", 1.0)
    return _CACHE["idx"]


# ---------------------------------------------------------------- citation hops (graph.tsv, no network)

def resolve(ident):
    """Corpus row of a key / DOI / arXiv id / Zenodo id (case-insensitive; doi.org URL, 'doi:' and 'arXiv:' prefixes ok)."""
    rows = papers()
    x = ident.strip()
    x = re.sub(r"^(https?://(dx\.)?doi\.org/|doi:)", "", x, flags=re.I)
    x = re.sub(r"^(https?://arxiv\.org/(abs|pdf)/|arxiv:)", "", x, flags=re.I)
    x = re.sub(r"v\d+$", "", x).lower()
    for r in rows.values():
        for f in ("key", "doi", "arxiv", "zenodo"):
            v = re.sub(r"v\d+$", "", (r.get(f) or "").lower()) if f == "arxiv" else (r.get(f) or "").lower()
            if v and v == x:
                return r
    from principia import id_aliases, idents

    pid = id_aliases.parse_hexagon(ident) or idents.parse(ident)
    for key in id_aliases.keys_for(*pid, direct=False) if pid else []:
        if key in rows:
            return rows[key]
    return None


def hops(ident, direction, sort="pagerank", n=20):
    """Rows of the papers `ident` cites (direction 'refs') or that cite it ('cited-by'), within the corpus graph.
    Returns (row, [rows]) or (None, error text)."""
    me = resolve(ident)
    if me is None:
        return None, f"not in the corpus table (papers.tsv): {ident}"
    gp = corpus_file("graph.tsv")
    if not gp.is_file():
        return None, "graph.tsv not found"
    a, b = ("from", "to") if direction == "refs" else ("to", "from")
    rows = papers()
    out, seen = [], set()
    with open(gp, encoding="utf-8") as f:
        next(f, None)
        for line in f:
            c = line.rstrip("\n").split("\t")
            if len(c) >= 2:
                src, dst = (c[0], c[1]) if direction == "refs" else (c[1], c[0])
                if src == me["key"] and dst in rows and dst not in seen:
                    seen.add(dst)
                    out.append(rows[dst])
    if sort == "date":
        out.sort(key=lambda r: (-int(r.get("year") or 0), -r["pagerank"]))
    else:
        out.sort(key=lambda r: -r["pagerank"])
    return me, out[:n] if n else out


def run_hops(ident, direction, sort, n, as_json=False):
    me, rows = hops(ident, direction, sort or "pagerank", n)
    if me is None:
        print(f"corpus: {rows}", file=sys.stderr)
        return 1
    if as_json:
        print(json.dumps({"paper": me["key"], "direction": direction, "papers": rows}, ensure_ascii=False))
        return 0
    verb = "cites" if direction == "refs" else "is cited by"
    print(f"{(me.get('citation') or me['key'])[:110]} {verb} (in corpus, sort {sort or 'pagerank'}, top {len(rows)}):")
    for r in rows:
        print(f"  pr={r['pagerank']:.4f} | {(r.get('citation') or r['key'])[:130]} | {r.get('url') or r['key']}")
    if not rows:
        print("  (none in the corpus graph)")
    return 0


# ---------------------------------------------------------------- --rebuild (public clones)

def rebuild_targets():
    """[(library key, source, papers.tsv row)] of papers with an open-access full text that the library lacks."""
    out = []
    for r in papers().values():
        src = (r.get("access") or "").split(":")[-1] if (r.get("access") or "").startswith(("pdf:", "oa", "arxiv", "zenodo")) else ""
        if not src and (r.get("access") or "").startswith("abstract-only") and not r.get("arxiv") and _impan(r):
            src = "impan"  # IMPAN's free copies are not marked open by OpenAlex (#601)
        elif not src and (r.get("access") or "").startswith("abstract-only") and not r.get("arxiv") and _figshare(r):
            src = "figshare"  # figshare deposits are public; OpenAlex often has no pdf_url (#611)
        if src not in ("oa", "arxiv", "zenodo", "impan", "figshare"):
            continue
        rec = {"key": r["key"], "ids": {"arxiv": r.get("arxiv") or ""}}
        lk = lib_key(rec)
        if not (library_dir() / lk / "text.txt").is_file():
            out.append((lk, src, r))
    return out


SCAN_BYTES = 1000  # a text.txt below this is a scan (same bar as prior_fulltext.MIN_TEXT_BYTES)


def _impan(r):
    from principia import impan
    return impan.is_impan(r.get("doi"))


def _figshare(r):
    from principia import figshare
    return figshare.is_figshare(r.get("doi"))


def _pdf_url(src, r):
    """Open-access PDF url for a papers.tsv row (arXiv direct; Zenodo and OpenAlex via their record APIs)."""
    from principia import lit
    if src == "arxiv" and r.get("arxiv"):
        return "https://arxiv.org/pdf/" + re.sub(r"v\d+$", "", r["arxiv"])
    if src == "zenodo":
        zid = re.sub(r"\D", "", (r.get("zenodo") or r.get("doi") or "").split("zenodo.")[-1])
        d = lit.fetch_json("https://zenodo.org/api/records/" + zid, pace="zenodo")
        pdfs = [f for f in d.get("files", []) if f.get("key", "").lower().endswith(".pdf")]
        return pdfs[0]["links"]["self"] if pdfs else None
    d = lit.fetch_json("https://api.openalex.org/works/" + r["key"], pace="openalex-oa")
    return ((d.get("best_oa_location") or {}).get("pdf_url")) or None


FULLTEXT_PACE = (("zenodo", 3.0), ("openalex-oa", 1.0), ("arxiv", 3.1))  # seconds between requests per host


def _default_paces(lit):
    """Pace the full-text hosts (FULLTEXT_PACE) unless lit.PACE already has a value for them."""
    for host, seconds in FULLTEXT_PACE:
        lit.PACE.setdefault(host, seconds)


def fetch_paper(lk, src, r):
    """Fetch one paper's open-access PDF (src arxiv|zenodo|oa|impan|figshare; r a papers.tsv-like row) into work/library/<lk> through
    `lib add`, paced via lit.PACE, never around a 403 or a block. -> (ok, message); never raises."""
    import shutil
    import tempfile
    from principia import lit
    _default_paces(lit)
    tmp = tempfile.mkdtemp(prefix="corpus-pdf-")
    try:
        if src in ("oa", "impan") and not r.get("arxiv") and _impan(r):
            from principia import impan
            try:
                data = impan.fetch_pdf(r["doi"])
            except impan.Unreachable as e:
                return False, f"impan unreachable: {e}"
        elif src in ("oa", "figshare") and not r.get("arxiv") and _figshare(r):
            from principia import figshare
            try:
                data = figshare.fetch_pdf(r["doi"])
            except figshare.Unreachable as e:
                msg = str(e)
                return False, ("no open pdf link (figshare: " + msg + ")") if "no open pdf" in msg else f"figshare unreachable: {msg}"
        else:
            url = _pdf_url(src, r)
            if not url:
                return False, "no open pdf link"
            data = lit.fetch(url, pace={"arxiv": "arxiv", "zenodo": "zenodo"}.get(src, "openalex-oa"),
                             headers={"Accept": "application/pdf"}, timeout=90)
            if data[:5] != b"%PDF-":
                return False, "not a pdf"
        pdf = Path(tmp) / "paper.pdf"
        pdf.write_bytes(data)
        res = subprocess.run([str(paths.ROOT / "p"), "lib", "add", lk, str(pdf), r.get("citation") or lk],
                             capture_output=True, text=True, timeout=300)
        if res.returncode:
            return False, f"lib add failed: {res.stderr.strip()[-120:]}"
        txt = library_dir() / lk / "text.txt"
        if not txt.is_file() or txt.stat().st_size < SCAN_BYTES:
            return True, f"scan: no text layer, needs OCR (./p lib ocr {lk})"
        return True, ""
    except Exception as e:  # noqa: BLE001  (a 403/404/timeout skips the paper; no workaround)
        return False, f"{type(e).__name__}: {str(e)[:80]}"
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def rebuild(dry_run=False, limit=0):
    """Refetch open-access full text for papers.tsv rows (access pdf:oa/arxiv/zenodo) into work/library (local only,
    never committed; paced via lit.PACE), then build the FTS index. Never routes around a block: a 403 is skipped."""
    from principia import lit
    todo = rebuild_targets()
    if limit:
        todo = todo[:limit]
    print(f"corpus rebuild: {len(todo)} paper(s) with open-access full text missing from {library_dir()}")
    if dry_run:
        for lk, src, r in todo:
            print(f"  would fetch [{src}] {lk} <- {(r.get('citation') or '')[:90]}")
        return 0
    _default_paces(lit)
    ok = 0
    need_ocr = []
    for lk, src, r in todo:
        good, msg = fetch_paper(lk, src, r)
        print(f"  {'ok' if good else 'skip'} {lk}" + ("" if good and not msg else f": {msg}"))
        ok += good
        if good and msg.startswith("scan:"):
            need_ocr.append(lk)
    if need_ocr:
        print(f"corpus rebuild: need OCR ({len(need_ocr)}): " + " ".join(need_ocr))
    print(f"corpus rebuild: {ok}/{len(todo)} fetched; building the index ...")
    return build_fts()


def link(r):
    """The best address of a record for a person: arXiv id, then DOI URL, url, OpenAlex page, else its key."""
    ids = r.get("ids") or {}
    if ids.get("arxiv"):
        return "arXiv:" + ids["arxiv"]
    if ids.get("doi"):
        return "https://doi.org/" + ids["doi"]
    if r.get("url"):
        return r["url"]
    if ids.get("oa"):
        return "https://openalex.org/" + ids["oa"]
    return r.get("key") or ""


def around(text, qt, width=240):
    """A window of text centred on the first query-term match."""
    text = " ".join((text or "").split())
    low = text.lower()
    pos = [low.find(t) for t in qt if t in low]
    pos = [p for p in pos if p >= 0]
    start = max(0, (min(pos) if pos else 0) - width // 4)
    seg = text[start:start + width]
    return ("..." if start else "") + seg + ("..." if start + width < len(text) else "")


def make_hit(score, r, label, text, qt):
    """The hit dict `lit corpus` prints and --json emits (one shape for the old and the unified path)."""
    return {"source": "corpus", "key": r.get("key"), "title": r.get("citation") or r.get("key"), "year": r.get("year"), "authors": [],
            "id": link(r), "url": link(r) if link(r).startswith("http") else None, "score": round(score, 2),
            "refereed": r.get("refereed"), "pr": pagerank(r), "tier": tier(r), "claims_full_proof": claims_full_proof(r), "kind": label, "snippet": around(text, qt), "abstract": "",
            "library_key": r.get("library_key") if r.get("fulltext") == "y" else None,
            "statements": [{"label": _stmt_label(s), "text": s.get("text") or ""} for s in (r.get("statements") or [])[:3]],
            "full_abstract": r.get("abstract") or "", "cards": _cards_for(r.get("key"))}


def _cards_for(key):
    from principia import cards
    return cards.for_paper(key)


def search_hits(q, n=8):
    from principia import unified
    if unified.engine() == "unified":
        return unified_hits(q, n)
    idx = load()
    qt = tokens(q)
    return [make_hit(s, r, label, text, qt) for s, r, label, text in idx.search(q, n)]


def unified_hits(q, n=8):
    """`lit corpus` over the unified index (source corpus, kind work): same hit shape as the old path, plus red_flags
    and quality. An id typed alone (doi:, arXiv:, OpenAlex W...) resolves directly."""
    from principia import idents, unified
    idx = load()
    bykey = _by_key(idx)
    qt = tokens(q)
    phrase = " ".join(q.lower().split()) if len(qt) > 1 else ""
    ix = unified.Index()
    try:
        pid = idents.parse(q)
        uh = [h for h in ix.lookup(*pid) if h["source"] == "corpus" and h["kind"] == "work"] if pid else []
        if not pid:
            uh = ix.search(q, n, {"source": "corpus", "kind": "work"})
    finally:
        ix.close()
    out = []
    for h in uh[:n]:
        r = bykey.get(h["id"].split(":", 1)[1])
        if r is None:
            continue
        ssc, label, text = idx.best_snippet(r, qt, phrase)
        if (not label or label == "abstract") and h.get("snippet_label") == "text" and h.get("snippet"):
            label, text = "text", h["snippet"]
        mh = make_hit(h["score"], r, label, text, qt)
        mh.update(red_flags=h.get("red_flags") or [], quality=h.get("quality"), signals=h.get("signals") or {},
                  trust=h.get("trust"), subkind=h.get("subkind"), record_kind=h.get("kind"))
        out.append(mh)
    return out


def fulltext_lines(h, q, maxn=3):
    """Up to maxn best lines of work/library/<key>/text.txt for the query terms, each with 1 line of context either side."""
    key = h.get("library_key")
    p = library_dir() / key / "text.txt" if key else None
    if not p or not p.is_file():
        return None
    qt = list(dict.fromkeys(tokens(q)))
    phrase = " ".join(q.lower().split())
    try:
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return None
    sc = []
    for i, ln in enumerate(lines):
        low = ln.lower()
        m = sum(1 for t in qt if t in low) + (2 if phrase and phrase in " ".join(low.split()) else 0)
        if m:
            sc.append((m, -i, i))
    sc.sort(reverse=True)
    out, used = [], set()
    for m, _, i in sc:
        if any(abs(i - j) < 3 for j in used):
            continue
        used.add(i)
        out.append((i + 1, [x.strip()[:200] for x in lines[max(0, i - 1):i + 2]]))
        if len(out) >= maxn:
            break
    return sorted(out)


def fmt_hit(h, mode="", q=""):
    """A hit as text: one head line (citation, refereed/tier/flags, link, pr), then per mode (brief, long, fulltext)
    the snippet, statements, abstract, result cards and matching library lines."""
    ref = {"y": "refereed", "preprint": "preprint", "n": "unrefereed"}.get(h.get("refereed"), "?")
    pr = f" | pr={h['pr']:.4f}" if h.get("pr") else ""
    if h.get("tier"):
        ref += f", tier {h['tier']}"
    if h.get("claims_full_proof"):
        ref += ", CLAIMS FULL PROOF (unverified)"
    flags = [f for f in h.get("red_flags") or [] if f != "claims full proof"]
    if flags:
        ref += " | !! " + "; ".join(flags)
    head = f"[corpus] {h['title'][:140]} | {ref} | {h['id']}{pr}"
    from principia import lean_attached
    lean = lean_attached.card_line(h)
    if mode == "brief":
        return head + (f"\n    {lean}" if lean else "")
    lines = [head] + ([f"    {lean}"] if lean else [])
    if h.get("snippet"):
        lines.append(f"    {h['kind'] or 'match'}: {h['snippet']}")
    if mode == "long":
        for s in h.get("statements") or []:
            if s["label"] != h.get("kind"):
                lines.append(f"    {s['label']}: {' '.join(s['text'].split())[:240]}")
        if h.get("full_abstract") and h.get("kind") != "abstract":
            lines.append("    abstract: " + " ".join(h["full_abstract"].split())[:500])
    if h.get("cards"):
        from principia import cards
        lines.extend("    " + x for x in cards.card_lines(h["cards"]))
    if mode == "fulltext":
        ft = fulltext_lines(h, q)
        if ft is None:
            lines.append("    (no full text in the library for this paper)")
        elif not ft:
            lines.append("    (full text has no line matching the query terms)")
        for ln, ctx in ft or []:
            lines.append(f"    text.txt:{ln}: " + " / ".join(ctx))
    return "\n".join(lines)


def run_lit(q, n, mode="", as_json=False):
    """`lit corpus` entry. Returns exit code."""
    try:
        hits = search_hits(q, n)
    except Missing as e:
        print(f"{e}  [skipped: corpus (index not built)]", file=sys.stderr)
        return 1
    if as_json:
        print(json.dumps({"query": q, "hits": hits} | ({"experiments_active": flags.active_experiments()} if flags.active_experiments() else {}), ensure_ascii=False))
        return 0
    for h in hits:
        print(fmt_hit(h, mode, q))
    if not hits:
        print("(no hits)")
    return 0


# ---------------------------------------------------------------- prior

NUM = re.compile(r"(?<![\w.])(\d*\.\d+|\d{5,})(?![\w])")
KEYS = re.compile(r"\b(theorem|lemma|proposition|corollary|we prove|we show|proved|equivalent|if and only if|iff|"
                  r"bound|constant|conjecture|density|asymptotic|at least|at most)\b", re.I)


def _ndigits(s):
    return sum(c.isdigit() for c in s)


_BARE_ARXIV = re.compile(r"(?<![\w.])\d{2}(?:0[1-9]|1[0-2])\.\d{4,5}(?:v\d+)?(?![\w.]*\d)")  # 0910.1944 without the arXiv: prefix


def mask_ids(text):
    """text with every id blanked out (same length): the registry's CURIEs in any spelling (`arXiv:2611.39424`, `zbl:0820.11006`,
    `PALOMAR-2026-12-13-000034`, DOIs, ORCIDs, ISBNs, Stacks tags, `n-...`; litkit.curie.spans), a bare arXiv-shaped
    `0910.1944`, and SHA-like hex runs, so that constants_of / NUM do not read '0910.1944', '10.4236', '0567.10006' or
    '2611.39424' as numeric constants."""
    from principia.litkit import curie
    text = curie.mask(text or "", urls=False)
    spans = [m.span() for m in _BARE_ARXIV.finditer(text)]
    spans += [m.span() for m in re.finditer(r"\b[0-9a-f]{20,}\b", text, re.I)]
    if not spans:
        return text
    out = list(text)
    for a, b in spans:
        out[a:b] = " " * (b - a)
    return "".join(out)


_BARS = re.compile(r"(?<![\w])_+(?:\s+_+)+(?![\w])|_{3,}")  # OCR'd fraction bars: "3 4 _ _", "______"


def junk_statement(text):
    """Is an extracted statement mostly OCR garbage (fraction-bar underscores, words glued together, hardly any letters)?
    Such text matches nothing honestly and, long and full of the query's symbols, can outrank the right page."""
    ns = re.sub(r"\s", "", text or "")
    if not ns:
        return True
    toks = (text or "").split()
    if _BARS.search(text):
        return True
    if sum(c.isalpha() for c in ns) / len(ns) < 0.3:
        return True
    return len(toks) >= 12 and sum(1 for w in toks if len(re.sub(r"[^A-Za-z]", "", w)) >= 20) / len(toks) > 0.1


def num_iter(text):
    """NUM matches of text outside id-shaped spans."""
    return NUM.finditer(mask_ids(text))


def constants_of(text, min_sig=0):
    """The numeric constants of a text. min_sig > 0 also drops decimals with fewer significant digits (the sweep passes 5:
    a constant of 4 digits or fewer, 0.0025 or 1.253, is a coincidence, not evidence; backlog #338)."""
    out = []
    for m in num_iter(text):
        s = m.group(1)
        if "." in s and _ndigits(s) < 4:
            continue
        if "." not in s and (len(s) == 4 or 1900 <= int(s) <= 2100):
            continue
        if "." not in s and len(s.rstrip("0")) < 3:
            continue  # 10000, 200000: a round number, not a constant (it "matched" a paper's constants list in the 18 Dec sweep)
        s = s.strip(".")
        if "." in s and min_sig and sig_digits(s) < min_sig:
            continue
        if s and s not in out:
            out.append(s)
    return out


MIN_SIG = 4  # significant digits both decimals need to count as the same constant


def sig_digits(s):
    """Significant digits of a decimal string: 0.006180 -> 4, 1.5849 -> 5."""
    return len(s.replace(".", "").lstrip("0"))


def num_match(a, b):
    """Do two decimal strings agree to the digits of the shorter one (rounding or truncation)?"""
    if ("." in a) != ("." in b):
        return False
    if "." not in a:
        return a == b
    da, db = len(a.split(".")[1]), len(b.split(".")[1])
    d = min(da, db)
    if d < 3 or min(sig_digits(a), sig_digits(b)) < MIN_SIG:
        return False  # 0.005 ~ 0.004 "agree" to the shorter's last digit: a short decimal is a coincidence, not a constant
    try:
        return abs(float(a) - float(b)) <= 10.0 ** (-d) * 1.0001
    except ValueError:
        return False


def claims_of(text):
    """Claim sentences of a note (markdown, code and links stripped): those with a constant, a claim keyword or a digit;
    at most 30, each cut to 400 chars."""
    text = re.sub(r"```.*?```", " ", text or "", flags=re.S)
    text = re.sub(r"[`*_#>|]", " ", text)
    text = re.sub(r"\bn-[0-9a-f]{6,}\b|https?://\S+", " ", text)
    out = []
    for s in re.split(r"(?<=[.!?])\s+(?=[A-Z(\\$])|\n+", text):
        s = " ".join(s.split())
        if len(s) < 25 and not constants_of(s):
            continue
        if constants_of(s) or KEYS.search(s) or re.search(r"\d", s):
            out.append(s[:400])
    return out[:30]


def free_claims(text):
    """Free text with no claim marker (no number, no "theorem"/"we prove"): its sentences of >= 4 words are the claims,
    so `prior "No nontrivial cycle has one increasing run"` still searches. A note id's body never gets here empty."""
    out = [" ".join(s.split()) for s in re.split(r"(?<=[.!?])\s+|\n+", text or "")]
    return [s[:400] for s in out if len(s.split()) >= 4][:5]


def prior_text(arg):
    """The note body for a note id (cache, then API), else the argument itself."""
    if re.fullmatch(r"n-[0-9a-f]+", arg):
        from principia import notefetch
        try:
            idx = notefetch.load_index()
            slug = idx["notes"].get(arg)
            body = notefetch.cached_body(slug) if slug else None
            sec = notefetch.section(body, arg) if body else None
            if sec:
                return sec
        except Exception as e:  # noqa: BLE001  the cache is a shortcut: say why it failed, then ask the API
            note(f"prior: notes cache unreadable for {arg} ({type(e).__name__}: {e}); fetching from the API")
        from principia import api
        return (api.note(arg) or {}).get("body") or ""
    return arg


def prior(text, n=8, min_sig=0):
    """The corpus-only prior-art ranking (`--engine old`, and the sweep without the unified index): constants matched in
    paper number pools plus each claim sentence searched in the corpus. -> ([(record, score, why)], constants, claims)."""
    idx = load()
    consts = constants_of(text, min_sig)
    claims = claims_of(text)
    agg = {}  # record index -> {"score", "why": [(w, str)]}

    def add(i, w, why):
        a = agg.setdefault(i, {"score": 0.0, "why": []})
        a["score"] += w
        if why not in a["why"]:
            a["why"].append(why)

    for r, c, where, v in idx.const_matches(consts):
        add(idx.pos(r), 5 + min(_ndigits(c), 8) * 0.5, f"constant {c} matches {_short(r.get('citation') or '')} {where} ({v})")
    for cl in claims:
        qt = tokens(cl)
        if len(qt) < 3:
            continue
        for s, r, label, txt in idx.search(cl, 3):
            i = idx.pos(r)
            add(i, min(s, 12) * 0.4, f"claim \"{cl[:70]}\" ~ {label}: {around(txt, qt, 110)}")
    ranked = sorted(agg.items(), key=lambda kv: -kv[1]["score"])[:n]
    return [(idx.recs[i], a["score"], a["why"]) for i, a in ranked], consts, claims


def prior_weight(score, cap=12):
    """Claim-match weight of one unified hit: 0.4 per point up to `cap`, then 0.05 per point: the cap no longer ties every
    strong match at 4.8, and the unified score already carries the quality weight and the full-proof-claim demotion,
    so ties break toward the better-vouched work. The literature lane uses LIT_CAP (see LIT_LANE)."""
    return 0.4 * min(score, cap) + 0.05 * max(0.0, score - cap)


# Claim searches run in two lanes (backlog #316). The literature lane is papers and their twins (corpus, aac, oam, sc, md, ccc,
# pa, reservoir): its own top-NN per claim, a lower quality weight (the vouched survey papers Tao/Lagarias/Guy no longer win
# every note) and a higher weight cap (a strong statement match counts more than a weak one). The project lane (atlas, fc, stacks:
# the project's own statements, Lean declarations, Stacks lemmas) is searched on its own, so it can no longer fill the literature
# slots; `lit_only=True` (the sweep, `prior --lit-only`) leaves it out. Before this, one search over every source took the
# top 3 per claim and the [atlas] statements, written in the note's own vocabulary, took them: the two calibration
# true positives fell from 48/38 to 21.7/15.5 (PRIOR-SWEEP.md).
LIT_SOURCES = ("corpus", "aac", "oam", "sc", "md", "ccc", "pa", "reservoir")
PROJECT_SOURCES = ("atlas", "fc", "stacks")
LIT_LANE = dict(nn=6, qw=1.0, cap=20)


_CLAIM_CACHE = {}
_SHARED_IX = {}  # (pid, Index class, db sig) -> the unified.Index unified_prior reuses (its memos and temp tables persist)


def _shared_index(sig):
    """One read-only unified.Index per process and index file state (sig = _db_sig), reused across unified_prior calls so
    its per-object memos (term df, record count, rowset temp tables) are built once per sweep, not once per note. A
    rebuilt index file (new sig), a forked worker (new pid) or a swapped Index class gets a fresh one. The works ledger is
    re-read on every call (works.membership() is mtime-cached), and the memos that depend on it are dropped when it changed."""
    from principia import unified
    key = (os.getpid(), unified.Index, sig)
    ix = _SHARED_IX.get(key)
    if ix is None:
        for old in _SHARED_IX.values():
            try:
                old.close()
            except sqlite3.Error:  # already closed or broken; it is dropped either way
                pass
        _SHARED_IX.clear()
        ix = _SHARED_IX[key] = unified.Index()
        return ix
    before = ix.works
    ix.works = None
    if ix.membership() is not before:  # ledger changed: work keys computed from the old one are stale
        ix.__dict__.pop("_grp_cache", None)
        ix.__dict__.pop("_grp_work", None)
    return ix


def _db_sig(path):
    """Cheap identity of the unified index file (path, mtime, size, wal size): a cache key that a rebuild invalidates."""
    try:
        st, w = os.stat(path), 0
        try:
            w = os.stat(str(path) + "-wal").st_size
        except OSError:
            pass
        return (str(path), st.st_mtime_ns, st.st_size, w)
    except OSError:
        return (str(path), 0, 0, 0)


# Sources the claim lanes never read. erd (erdosproblems.ai library pages, 19 Dec) are twins of corpus papers: in the project lane
# their text hit resolved to the paper and was added on top of its own score (+5 to +6), so Simons-de Weger, Bernstein 1994 and
# Terras, the papers that happen to have an erd page, jumped over the right answer in four eval rows (prior:cdb0e921c4,
# 6fc933b158, 2c06b254c6, dfe2dba7c4). A page's presence is no evidence that the paper states the claim.
# library: our own summaries of held papers, like erd no evidence a paper states a claim (#461)
CLAIM_SKIP = ("erd", "parts", "missing", "fringe", "library")  # fringe: metadata-only neighbours (#260)


def lane_sources(lane):
    """The unified sources one claim lane searches: lit / lit-canon the literature sources, project the other local ones."""
    from principia import unified
    if lane in ("lit", "lit-canon"):
        return LIT_SOURCES
    return tuple(s for s in unified.LOCAL_SOURCES if s not in LIT_SOURCES and s not in CLAIM_SKIP)


def _claim_hits(ix, bykey, cl, qt, nn, lane="lit"):
    """[(record id, record, weight, why)] for one claim sentence searched in one lane's local sources (see unified_prior).
    A statement child of an oam manuscript counts as its parent (the record keeps the child's id, title
    "<label> in <parent>" and statement), one row per parent. Notes and work/ children are matched by internal_prior."""
    from principia import children, unified
    out = []
    from principia import unified_parts
    srcs = lane_sources(lane)
    qw, cap = (LIT_LANE["qw"], LIT_LANE["cap"]) if lane == "lit" else (unified.PRIOR_QW, 12)
    with unified_parts.route("prior"):  # the plain scoring ranks claim sentences better (#297)
        found = ix.search(cl, nn, {"source": ",".join(srcs)}, qw=qw)
    for h in found:
        child = (h["source"] in children.SOURCES and h["kind"] == "statement" and h.get("parent")
                 and h["parent"] != h["id"])
        title = f"{h['title']} in {h.get('parent_title') or h['parent']}" if child else h["title"]
        label = f"{h['title']} of {h['parent']}" if child else h.get("snippet_label") or "text"
        if h["source"] == "corpus":
            rid = (h.get("parent") or h["id"]) if h["kind"] == "statement" else h["id"]
            rec = bykey.get(rid.split(":", 1)[1])
        else:  # a ccc/oam/... twin of a corpus paper (same_as group) counts as that paper
            mem = ix.membership().members.get(h.get("work") or "", [])
            twin = next((m for m in sorted(mem) if m.startswith("corpus:")), None)  # same work, the corpus copy
            if twin is None and h.get("grp"):  # no ledger entry: the build-time same_as group
                row = ix.db.execute("SELECT id FROM records WHERE grp=? AND source='corpus' AND kind='work' ORDER BY id "
                                    "LIMIT 1", (h["grp"],)).fetchone()
                twin = row[0] if row else None
            rec = bykey.get(twin.split(":", 1)[1]) if twin else None
            rid = twin if rec else h["parent"] if child else h["id"]
        if rec is None:
            rec = {"citation": f"[{h['source']} {h['kind']}/{h['subkind']}] {title}", "key": h["id"],
                   "abstract": h.get("snippet") or ""}
            if child:
                rec["statement"] = h.get("snippet") or ""
        out.append((rid, rec, prior_weight(h["score"], cap),
                    f"claim \"{cl[:70]}\" ~ {label}: {around(h.get('snippet') or '', qt, 110)}"))
    return out


def const_hits(idx, consts):
    """[(key, record, weight, why)] for the constants of a text that equal a number in a paper's pool. One paper number counts
    once however many of the note's constants round to it (1.253142, 1.2532 and 1.25297 all "match" an abstract's 1.253);
    the weight follows the digits both sides share."""
    out, seen = [], set()
    for r, c, where, v in idx.const_matches(consts):
        if "." in c and (r.get("key"), str(v)) in seen:
            continue
        seen.add((r.get("key"), str(v)))
        out.append(("corpus:" + str(r.get("key")), r, 5 + min(_ndigits(c), _ndigits(str(v)), 8) * 0.5,
                    f"constant {c} matches {_short(r.get('citation') or '')} {where} ({v})"))
    return out


def quoting_docs(ix, note_id):
    """Ids (without '#<statement>') of the unified records whose text quotes the note id `n-<hex>`: a document that quotes
    a note was written after it, often reposting it, so it cannot be that note's prior art. Exact id only. The note
    itself is in the set, and a quoting statement child (cfts) drops its whole parent."""
    q = '"' + note_id.replace("-", " ") + '"'  # fts5 tokens "n" + hex, adjacent
    sql = " UNION ".join([f"SELECT r.id FROM {t} JOIN records r ON r.rowid={t}.rowid WHERE {t} MATCH ?" for t in ix.tables()]
                         + ["SELECT c.rid FROM body JOIN chunks c ON c.rowid=body.rowid WHERE body MATCH ?"])
    rows = ix.db.execute(sql, (q,) * (len(ix.tables()) + 1))
    return {r[0].split("#")[0] for r in rows} | {"notes:" + note_id}


_UNIT = r"(?:one|two|three|four|five|six|seven|eight|nine|ten|first|second|third|fourth|fifth|sixth|seventh|eighth|ninth|tenth)"
_BIG = (r"(?:eleven|twelve|(?:thir|four|fif|six|seven|eigh|nine)teen|twenty|thirty|forty|fifty|sixty|seventy|eighty|ninety|hundred|"
        r"thousand|million|(?:eleven|twelf|(?:thir|four|fif|six|seven|eigh|nine)teen|twent|thirt|fort|fift|sixt|sevent|eight|ninet)(?:th|ieth)|"
        r"hundredth|thousandth)s?")
# a chain of two or more number words ('hundred-sixty-seventh'), or one big one ('seventy'); a lone 'one', 'two', 'first',
# 'second' or 'seventh' stays (they are content words: 'first meeting', 'seventh cyclotomic polynomial')
_NUMWORDS = re.compile(rf"\b(?:(?:{_UNIT}|{_BIG})(?:[- ](?:{_UNIT}|{_BIG}))+|{_BIG})\b", re.I)


def drop_number_words(text):
    """Spelled-out numbers ('hundred-sixty-seventh', 'seventy') are not content words: a templated note counting through
    them matched any paper that says 'seventy years' (#604). Used by the sweep (drop_numwords)."""
    return _NUMWORDS.sub(" ", text)


def unified_prior(text, n=8, lit_only=False, min_sig=0, note_id=None, drop_numwords=False):
    """prior() over the unified index: constants still match corpus papers (statements, abstracts, constants lists);
    claim sentences are searched in every non-internal local source (corpus, aac, stacks, fc, oam, sc, md, ccc, pa,
    reservoir), so a note can match a Stacks lemma or an aac theorem. An oam statement child counts as its manuscript.
    Statements of notes and work/ files are not literature: `./p prior` lists them in its project section. Rows are (record, score, why) as in prior();
    a non-corpus record is a dict with citation = title, key = unified id (corpus.link() shows the id).
    lit_only: leave the project lane (atlas, fc, stacks) out, as the sweep does: those are not literature.
    min_sig: decimals with fewer significant digits are not constant evidence (the sweep passes 5).
    note_id: the note being checked; candidates that quote it are dropped (quoting_docs).
    drop_numwords: leave spelled-out numbers ('hundred-sixty-seventh', 'seventy') out of the claims: a templated note counting
    through them matched any paper saying 'seventy years' or any page with 'seventh' (#604; the sweep sets it)."""
    from principia import unified
    idx = load()
    consts = constants_of(text, min_sig)
    claims = claims_of(drop_number_words(text) if drop_numwords else text) or free_claims(text)
    agg = {}

    def add(k, rec, w, why):
        a = agg.setdefault(k, {"rec": rec, "score": 0.0, "why": [], "best": w})
        if w > a["best"]:  # the best-matching parent or child is the one shown
            a["rec"], a["best"] = rec, w
        a["score"] += w
        if why not in a["why"]:
            a["why"].append(why)

    for k, r, w, why in const_hits(idx, consts):
        add(k, r, w, why)
    bykey = _by_key(idx)
    ix = None
    sig = _db_sig(unified.db_path())
    from principia import unified_parts
    if unified_parts.forced() != "v1" and flags.get("PRINCIPIA_PARTS_NUMPRIOR"):  # v2: numeric tokens, so 21/25 or x^{0.84} meets 0.84 (principia/numtok.py)
        ix = _shared_index(sig)
        if unified_parts.active(ix):
            have = {k for k, a in agg.items() if any(w.startswith("constant") for w in a["why"])}
            for r, sc, shared in unified_parts.num_hits(ix, text, {"source": "corpus"}):
                rid = r["parent"] if r["kind"] == "statement" and r["parent"] else r["id"]
                rec = bykey.get(rid.split(":", 1)[1])
                if rec is not None and rid not in have:
                    have.add(rid)
                    add(rid, rec, min(0.5 + 0.1 * sc, 2.5), f"numeric {', '.join(shared) or 'value'} matches "
                        f"{_short(rec.get('citation') or '')} ({r['kind']})")
    searched = list(claims)
    if flags.get("PRINCIPIA_PRIOR_ROSETTA") in ("jargon", "both"):  # the same claims in the outside terms of docs/ROSETTA.md
        from principia import jargon
        for cl in claims:
            t2, subs = jargon.translate(cl)
            if subs and t2 not in searched:
                searched.append(t2)
    for cl in searched:
        qt = tokens(cl)
        if len(qt) < 3:
            continue
        for lane in ("lit",) if lit_only else ("lit-canon", "project"):
            nn = LIT_LANE["nn"] if lane == "lit" else (6 if len(claims) <= 2 else 3)
            ck = (sig, cl, nn, lane)
            hits = _CLAIM_CACHE.get(ck)
            if hits is None:  # the same sentence recurs across passes (raw/jargon) and notes of one sweep
                if ix is None:
                    ix = _shared_index(sig)
                hits = _claim_hits(ix, bykey, cl, qt, nn, lane)
                if len(_CLAIM_CACHE) > 6000:
                    _CLAIM_CACHE.clear()
                _CLAIM_CACHE[ck] = hits
            for rid, rec, w, why in hits:
                add(rid, rec, w, why)
        from principia import card_lane  # result-card claims: stand in for a paper with no abstract or statements (#354)
        if ix is None:
            ix = _shared_index(sig)
        for c, w, sc in card_lane.search(cl):
            rec = bykey.get(c["paper_key"])
            if rec is not None:
                if card_lane.covered(rec, c, _voc_df(ix)):  # the other lanes read this paper: a card only supplements them
                    if sc < card_lane.COVERED_MIN:
                        continue
                    w *= card_lane.COVERED
                add("corpus:" + c["paper_key"], rec, w,
                    f"claim \"{cl[:70]}\" ~ card {c.get('result_id')}: {c['claim'][:110]}")
    if note_id:
        if ix is None:
            ix = _shared_index(sig)
        quoting = quoting_docs(ix, note_id)
        agg = {k: a for k, a in agg.items() if str(k).split("#")[0] not in quoting}
    ranked = sorted(agg.values(), key=lambda a: -a["score"])[:n]
    return [(a["rec"], a["score"], a["why"]) for a in ranked], consts, claims


def _voc_df(ix):
    """word -> document frequency of the word as an fts term in the unified index (0 when absent); for card_lane.garbled."""
    memo = ix.__dict__.setdefault("_voc_df", {})  # per index object: words recur across papers

    def df(word):
        if word not in memo:
            try:
                row = ix.db.execute("SELECT doc FROM fts_voc WHERE term=?", (word,)).fetchone()
                memo[word] = row[0] if row else 0
            except sqlite3.Error:
                memo[word] = 10**9  # no vocabulary: no evidence of garbling
        return memo[word]
    return df


def _prior_flags(r):
    """Red flags of a prior row from the unified index (corpus key or unified id); [] when it is not built."""
    from principia import unified
    if unified.engine() != "unified":
        return ["claims full proof"] if claims_full_proof(r) else []
    k = str(r.get("key") or "")
    try:
        db = sqlite3.connect(f"file:{unified.db_path()}?mode=ro", uri=True)
        try:
            row = db.execute("SELECT signals FROM records WHERE id IN (?,?) LIMIT 1", (k, "corpus:" + k)).fetchone()
        finally:
            db.close()
        return (json.loads(row[0] or "{}").get("red_flags") or []) if row else []
    except sqlite3.Error:
        return []


def _short(cite):
    """'Surname Year' from a citation like 'A. Surname and B. Other (1999) Title'; else its first 40 chars."""
    m = re.match(r"(.*?) \((\d{4})\)", cite or "")
    if not m:
        return (cite or "")[:40]
    au = m.group(1).split(",")[0].split(" and ")[0].split()[-1] if m.group(1) else ""
    return f"{au} {m.group(2)}"


def prior_main(argv):
    """`./p prior`: dispatches rediscovery / --internal-sweep / --sweep to their modules, else ranks one note or text."""
    from principia import unified_parts
    argv = unified_parts.take_flag(argv)  # --index v2: the partitioned index
    if argv[:1] == ["rediscovery"]:
        from principia import rediscovery
        return rediscovery.main(argv)
    if "--internal-sweep" in argv:
        from principia import internal_prior
        return internal_prior.main(argv)
    if "--sweep" in argv or "--fetch-fulltext" in argv:
        from principia import prior_sweep
        return prior_sweep.main(argv)
    n, args, refresh, engine, as_json, lit_only = 8, [], True, None, False, False
    expand = drop_numwords = False
    it = iter(argv)
    for a in it:
        if a == "--json":
            as_json = True
        elif a == "--engine":
            engine = next(it, None)
        elif a == "--n":
            n = int(next(it, 8))
        elif a == "--no-refresh":
            refresh = False
        elif a == "--lit-only":
            lit_only = True
        elif a == "--expand":
            expand = True
        elif a == "--drop-numwords":  # as the sweep scores: spelled-out numbers are not claim words
            drop_numwords = True
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        else:
            args.append(a)
    if not args:
        print('usage: principia prior <note-id | "free text"> [--n N] [--no-refresh]', file=sys.stderr)
        return 2
    try:
        text = prior_text(" ".join(args))
    except Exception as e:  # noqa: BLE001
        print(f"prior: could not read the note ({type(e).__name__}: {e})", file=sys.stderr)
        return 1
    note_id = " ".join(args) if re.fullmatch(r"n-[0-9a-f]+", " ".join(args)) else None
    try:
        from principia import unified
        if engine:
            flags.override("PRINCIPIA_LIT_ENGINE", engine)
        # the unified index (quality weight, claim demotion, every local source) when built; --engine old: corpus FTS
        rows, consts, claims = (unified_prior(text, n, lit_only=lit_only, note_id=note_id, drop_numwords=drop_numwords)
                                if unified.engine() == "unified" else prior(text, n))
    except Missing as e:
        print(e, file=sys.stderr)
        return 1
    is_note = note_id is not None
    if as_json:  # {"claims", "constants", "hits": papers and other records, "notes": project notes} (tools/lit_eval.py scope prior)
        hits = [{"title": r.get("citation", ""), "key": r.get("key"), "id": str(r.get("key") or ""), "link": link(r),
                 "score": round(sc, 2), "why": why[:3], "red_flags": _prior_flags(r)}
                | ({"statement": r["statement"]} if r.get("statement") else {}) for r, sc, why in rows]
        notes = []
        try:
            from principia import internal_prior
            quiet = lambda *_a, **_k: None  # noqa: E731
            nrows = (internal_prior.show(" ".join(args), 5, out=quiet, refresh=refresh, engine=engine) if is_note
                     else internal_prior.show_text(text, 5, out=quiet, engine=engine))
            notes = [{"id": r["id"], "title": r["title"], "author": r["author"], "date": r["date"],
                      "score": round(r["score"], 2)}
                     | ({"matched": r["matched"], "statement": r["statement"]} if r.get("matched") else {}) for r in nrows]
        except Exception as e:  # noqa: BLE001
            print(f"project notes: unavailable ({type(e).__name__}: {e})", file=sys.stderr)
        exp = _prior_expand(rows, text) if expand else None
        print(json.dumps({"claims": claims, "constants": consts, "hits": hits, "notes": notes}
                         | ({"related": exp["related"]} if exp else {})
                         | ({"experiments_active": flags.active_experiments()} if flags.active_experiments() else {}), ensure_ascii=False))
        return 0
    print(f"prior: {len(claims)} claim sentence(s), constants: {', '.join(consts) or 'none'}")
    for i, (r, sc, why) in enumerate(rows, 1):
        pr = pagerank(r)
        print((f"#{i} " if expand else "") + f"[{sc:5.1f}] {r.get('citation', '')[:130]} | {link(r)}" + (f" | pr={pr:.4f}" if pr else ""))
        if r.get("statement"):
            print(f"        statement: {r['statement'][:300]}")
        for w in why[:3]:
            print(f"        - {w}")
        from principia import cards
        for x in cards.card_lines(cards.for_paper(r.get("key"))):
            print(f"        {x}")
    if not rows:
        print("(no matches)")
    if expand:
        from principia import graphwalk
        exp = _prior_expand(rows, text)
        if exp:
            print("\n".join(graphwalk.format_related([], exp)))
    if is_note:
        try:
            from principia import internal_prior
            internal_prior.show(" ".join(args), 5, refresh=refresh, engine=engine)
        except Exception as e:  # noqa: BLE001
            print(f"earlier in project: unavailable ({type(e).__name__}: {e})", file=sys.stderr)
    else:
        try:
            from principia import internal_prior
            internal_prior.show_text(text, 5, engine=engine)
        except Exception as e:  # noqa: BLE001
            print(f"in the project: unavailable ({type(e).__name__}: {e})", file=sys.stderr)
    print(prior_footer())
    return 0


def _prior_expand(rows, text):
    """prior --expand: graph neighbours of the paper rows (principia/graphwalk.py); None when the graph is unavailable."""
    from principia import graphwalk
    hits = [{"id": str(r.get("key") or ""), "id_curie": "openalex:" + str(r.get("key") or "")} for r, _sc, _why in rows]
    try:
        return graphwalk.expand(hits, text)
    except Exception as e:  # noqa: BLE001  an optional extra never fails prior
        print(f"prior: --expand unavailable ({type(e).__name__}: {e})", file=sys.stderr)
        return None


def prior_footer():
    """One coverage line for `prior` (a first pass over the offline index only, like the footer of `lit <source>`)."""
    try:
        from principia import unified
        st = unified.stats() if unified.engine() == "unified" else None
    except Exception:  # noqa: BLE001  a footer never fails the command
        st = None
    what = (f"the offline unified index ({st['records']} records, built {(st['built'] or 'never')[:10]})" if st
            else "the corpus index (offline)")
    return f"coverage: searched {what} | not searched: live sources (arXiv, zbMATH, ...) -> ./p lit all \"<keywords>\""


def main(argv=None):
    return prior_main(list(sys.argv[1:] if argv is None else argv))
