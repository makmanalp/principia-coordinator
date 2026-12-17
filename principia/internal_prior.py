"""internal_prior: has an EARLIER project note by someone else already said this? (no LLM, no network)

  principia prior <n-id>                              (its "earlier in project:" section)
  [--no-refresh] [--engine old]  (checks the notes listing every 30 min, fetches changed pages; no local notes pages: falls back to the server-side notes search, top ~20 hits only, one line says so)
  principia prior --internal-sweep [--since D] [--limit N] [--channel RE] [--out FILE] [--rebuild] [--engine old]

Index: the UNIFIED index (principia/unified.py, `notes` source: records of kind internal/note, constants and key_terms in
`extra`, refreshed page by page: a changed, added or removed notes-cache page only touches its own notes; `./p notes scan`
fills the cache, default the main checkout's log/notes_cache, override with $PRINCIPIA_NOTES_CACHE). Bodies are read back
from the cache pages (trigram phrases). With no unified index built, or `--engine old`, the old work/prior-sweep/internal.sqlite
(FTS5 over the cache, same per-page refresh) is used instead: it is no longer built by default and can be deleted.
Per note: id, author, date (UTC), channel, title, body, constants (corpus.constants_of). Ranking of candidates:
BM25 over the note's rarest terms, + 5..9 per shared constant (corpus.num_match: 0.9499555 == 0.9499555271883305),
+ 0.4 per shared rare word-trigram (phrases); only notes by OTHER authors dated strictly BEFORE the note.
`cited` = the later note already names the earlier one (credit given). Sweep output: TSV, resumable (done ids skipped).
"""
import fcntl
import hashlib
import json
import os
import re
import sqlite3
import sys
import time
from pathlib import Path

from principia import corpus, paths

ANCHOR = re.compile(r'<a id="(n-[0-9a-f]{6,})"></a>\*(\d{4}-\d\d-\d\d \d\d:\d\d) UTC · @(\S+?)( .*?)?\*')
PAGE_N = re.compile(r"--p\d+$")
WORD = re.compile(r"[a-z][a-z0-9]{3,}")
STOP = set("that this with from have which then there their where when also such into over under each every than "
           "these those them they will would should could about because since while does done same only more most "
           "note proof lemma theorem following".split())
SCHEMA_VERSION = "2"
SINGLE = "_single"  # side cache of single notes fetched by the fallback: <cache>/_single/<n-id>.md
REFRESH_AFTER = 1800  # seconds between listing checks
MAX_REFRESH_PAGES = 60
SCHEMA = """
CREATE TABLE IF NOT EXISTS notes(rowid INTEGER PRIMARY KEY, id TEXT UNIQUE, author TEXT, date TEXT, channel TEXT,
  title TEXT, body TEXT, consts TEXT, page TEXT);
CREATE INDEX IF NOT EXISTS notes_page ON notes(page);
CREATE VIRTUAL TABLE IF NOT EXISTS notes_fts USING fts5(title, body, content='notes', content_rowid='rowid',
  tokenize='porter unicode61');
CREATE VIRTUAL TABLE IF NOT EXISTS notes_voc USING fts5vocab(notes_fts, 'row');
CREATE TABLE IF NOT EXISTS pages(name TEXT PRIMARY KEY, size INTEGER, mtime_ns INTEGER);
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
CREATE TRIGGER IF NOT EXISTS notes_ai AFTER INSERT ON notes BEGIN
  INSERT INTO notes_fts(rowid,title,body) VALUES(new.rowid,new.title,new.body); END;
CREATE TRIGGER IF NOT EXISTS notes_ad AFTER DELETE ON notes BEGIN
  INSERT INTO notes_fts(notes_fts,rowid,title,body) VALUES('delete',old.rowid,old.title,old.body); END;
"""
PHRASE_TOP, TRI_CHARS = 40, 12000
W_BM, W_TRI, TRI_CAP, BM_CAP = 0.15, 0.5, 12.0, 8.0
INT_W, INT_CAP, DEC_CAP = 1.5, 6.0, 25.0


def cache_dir():
    p = os.environ.get("PRINCIPIA_NOTES_CACHE")
    if p:
        return Path(p)
    if paths.NOTES_CACHE.is_dir():
        return paths.NOTES_CACHE
    cfg = os.environ.get("PRINCIPIA_CONFIG")
    return (Path(cfg).parent / "log" / "notes_cache") if cfg else paths.NOTES_CACHE


def db_path():
    return Path(os.environ.get("PRINCIPIA_INTERNAL_DB") or paths.ROOT / "work" / "prior-sweep" / "internal.sqlite")


def page_sigs(cache):
    """{page file name: (size, mtime_ns)} of the cache."""
    out = {}
    for f in sorted(Path(cache).glob("*.md")) + sorted(Path(cache).glob(SINGLE + "/*.md")):
        st = f.stat()
        out[f"{f.parent.name}/{f.name}" if f.parent.name == SINGLE else f.name] = (st.st_size, st.st_mtime_ns)
    return out


def parse_page(slug, body):
    """-> [dict(id, author, date, channel, title, body)] for every note section of one cached page."""
    ms = list(ANCHOR.finditer(body))
    out = []
    chan = PAGE_N.sub("", slug)
    prev_end = 0
    for i, m in enumerate(ms):
        h = body.rfind("\n## ", prev_end, m.start())
        title = body[h + 4:body.find("\n", h + 4)].strip() if h >= 0 else ""
        if h < 0 and body.startswith("## ", prev_end):
            title = body[prev_end + 3:body.find("\n", prev_end)].strip()
        if i + 1 < len(ms):
            e = body.rfind("\n## ", m.end(), ms[i + 1].start())
            e = ms[i + 1].start() if e < 0 else e
        else:
            e = len(body)
        prev_end = e
        out.append(dict(id=m.group(1), author=m.group(3), date=m.group(2), channel=chan, title=title,
                        body=body[m.end():e].strip()))
    return out


def iter_notes(cache):
    for f in sorted(Path(cache).glob("*.md")):
        try:
            yield from parse_page(f.stem, f.read_text(encoding="utf-8", errors="replace"))
        except OSError:
            continue


def page_notes(cache, name):
    """[note dict] of one cached page file or single-note side-cache file ([] when unreadable)."""
    try:
        text = (Path(cache) / name).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return []
    if name.startswith(SINGLE + "/"):  # first line: <!--channel:X-->, then a page-shaped section
        head, _, text = text.partition("\n")
        chan = head[len("<!--channel:"):-3] if head.startswith("<!--channel:") else ""
        return parse_page(chan, text)
    return parse_page(name[:-3], text)


def _insert_page(db, cache, name):
    """Insert the notes of one cached page (ids already present, from an earlier page, are skipped)."""
    n = 0
    single = name.startswith(SINGLE + "/")
    for r in page_notes(cache, name):
        if not single:  # the full page copy wins over a fetched single note
            db.execute("DELETE FROM notes WHERE id=? AND page LIKE ?", (r["id"], SINGLE + "/%"))
        cur = db.execute("INSERT OR IGNORE INTO notes(id,author,date,channel,title,body,consts,page) VALUES(?,?,?,?,?,?,?,?)",
                         (r["id"], r["author"], r["date"], r["channel"], r["title"], r["body"],
                          json.dumps(sig_consts(r["body"])), name))
        n += cur.rowcount
    return n


def build(cache, out, sigs=None, log=print):
    """Full build into a temp file, moved into place atomically."""
    t0 = time.time()
    sigs = page_sigs(cache) if sigs is None else sigs
    tmp = f"{out}.tmp-{os.getpid()}"
    if os.path.exists(tmp):
        os.remove(tmp)
    db = sqlite3.connect(tmp)
    db.executescript(SCHEMA)
    n = 0
    for name, (size, mt) in sigs.items():
        n += _insert_page(db, cache, name)
        db.execute("INSERT OR REPLACE INTO pages VALUES(?,?,?)", (name, size, mt))
    db.execute("INSERT INTO notes_fts(notes_fts) VALUES('optimize')")
    db.execute("INSERT OR REPLACE INTO meta VALUES('schema',?)", (SCHEMA_VERSION,))
    db.commit()
    db.close()
    os.replace(tmp, out)
    log(f"internal index: {out}: {n} notes, {round(time.time() - t0, 1)}s")
    return n


def stored_pages(out):
    """{page: (size, mtime_ns)} stored in the index, or None when it is missing or of another schema."""
    try:
        db = sqlite3.connect(f"file:{out}?mode=ro", uri=True)
        try:
            r = db.execute("SELECT v FROM meta WHERE k='schema'").fetchone()
            if not r or r[0] != SCHEMA_VERSION:
                return None
            return {n: (s, m) for n, s, m in db.execute("SELECT name,size,mtime_ns FROM pages")}
        finally:
            db.close()
    except sqlite3.Error:
        return None


def refresh(cache, out, sigs, old, log=print):
    """Incremental: delete+reinsert the notes of changed/added pages, delete those of removed pages."""
    t0 = time.time()
    db = sqlite3.connect(out, timeout=60)
    ch = [n for n, v in sigs.items() if old.get(n) != v]
    gone = [n for n in old if n not in sigs]
    try:
        with db:
            for name in ch + gone:
                db.execute("DELETE FROM notes WHERE page=?", (name,))  # trigger removes the FTS rows
                db.execute("DELETE FROM pages WHERE name=?", (name,))
            for name in sorted(ch, key=lambda n: n.startswith(SINGLE + "/")):  # pages before singles
                _insert_page(db, cache, name)
                db.execute("INSERT OR REPLACE INTO pages VALUES(?,?,?)", (name, *sigs[name]))
            if gone or ch:  # a removed page may have shadowed a single note: re-offer them (dups ignored)
                for name in sigs:
                    if name.startswith(SINGLE + "/") and name not in ch:
                        _insert_page(db, cache, name)
    finally:
        db.close()
    log(f"internal index: refreshed {len(ch)} changed/added + {len(gone)} removed page(s), {round(time.time() - t0, 1)}s")


def ensure(cache=None, out=None, rebuild=False, wait=300.0, log=print):
    """Open (building or refreshing under an flock when the cache changed) the index; -> read-only connection."""
    cache = Path(cache or cache_dir())
    out = Path(out or db_path())
    sigs = page_sigs(cache)
    old = stored_pages(out)
    if rebuild or old != sigs:
        os.makedirs(out.parent, exist_ok=True)
        with open(f"{out}.lock", "a") as lf:
            t0 = time.time()
            while True:
                try:
                    fcntl.flock(lf, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except OSError:
                    if time.time() - t0 >= wait:
                        raise RuntimeError(f"internal index lock busy: {out}.lock")
                    time.sleep(0.2)
            old = stored_pages(out)  # another process may have finished while we waited
            if rebuild or old is None:
                build(cache, str(out), sigs, log=log)
            elif old != sigs:
                refresh(cache, str(out), sigs, old, log=log)
    return sqlite3.connect(f"file:{out}?mode=ro", uri=True, timeout=60)


def _words(text):
    return [w for w in WORD.findall(re.sub(r"\bn-[0-9a-f]{6,}\b|https?://\S+", " ", (text or "").lower())) if w not in STOP]


def _trigrams(text):
    w = _words(text)
    return {" ".join(w[i:i + 3]) for i in range(len(w) - 2)}


def sig_consts(text):
    """corpus.constants_of minus short decimals (0.001, 0.5): at least 5 significant digits for a decimal."""
    return [c for c in corpus.constants_of(text) if "." not in c or len(c.replace(".", "").lstrip("0")) >= 5]


def query_terms(db, text, k=24):
    """The k rarest words of the text that occur in the index (by document frequency), rarest first."""
    ws = list(dict.fromkeys(_words(text)))
    scored = []
    for w in ws:
        r = db.execute("SELECT doc FROM notes_voc WHERE term=?", (w[:-1] if w.endswith("s") else w,)).fetchone()
        df = r[0] if r else 0
        if df:
            scored.append((df, w))
    scored.sort()
    return [w for _, w in scored[:k]]


def earlier(db, text, date, author, n=5, exclude_id=None, pool=200):
    """-> [dict(id, author, date, title, channel, score, consts, phrases, cited)] best earlier notes by other authors."""
    terms = query_terms(db, text)
    if not terms:
        return []
    expr = " OR ".join(f'"{t}"' for t in terms)
    consts = sig_consts(text)
    tri = _trigrams(text[:TRI_CHARS])
    cites = set(re.findall(r"\bn-[0-9a-f]{6,}\b", text or ""))
    rows = db.execute(
        "SELECT n.id,n.author,n.date,n.title,n.channel,n.body,n.consts,-bm25(notes_fts,3.0,1.0) FROM notes_fts "
        "JOIN notes n ON n.rowid=notes_fts.rowid WHERE notes_fts MATCH ? AND n.date < ? AND n.author != ? "
        "ORDER BY bm25(notes_fts,3.0,1.0) LIMIT ?", (expr, date, author, pool)).fetchall()
    # second candidate source: notes holding a long constant of this text (FTS prefix on its first digits), whatever
    # their bm25 rank (a 0.9499555 note must not be lost behind notes that merely share vocabulary)
    have = {r[0] for r in rows}
    for c in sorted(consts, key=len, reverse=True)[:6]:
        digs = c.replace(".", "").lstrip("0")
        if "." in c and len(digs) >= 7:
            rows += [r for r in db.execute(
                "SELECT n.id,n.author,n.date,n.title,n.channel,n.body,n.consts,0.0 FROM notes_fts "
                "JOIN notes n ON n.rowid=notes_fts.rowid WHERE notes_fts MATCH ? AND n.date < ? AND n.author != ? LIMIT 100",
                (f'"{digs[:7]}" *', date, author)) if r[0] not in have]
            have |= {r[0] for r in rows}
    cands = [(nid, au, dt_, title, chan, cj, bm, body) for nid, au, dt_, title, chan, body, cj, bm in rows]
    return _rank(cands, text, consts, n, exclude_id, lambda ref: ref)


def _rank(cands, text, consts, n, exclude_id, getbody):
    """cands: [(id, author, date, title, channel, consts json, bm25, ref)] -> the n best earlier-note dicts.
    Score = bm25 + shared constants + shared rare word-trigrams (bodies via getbody(ref), best candidates only)."""
    tri = _trigrams(text[:TRI_CHARS])
    cites = set(re.findall(r"\bn-[0-9a-f]{6,}\b", text or ""))
    pre = []
    for nid, au, dt_, title, chan, cj, bm, ref in cands:
        if nid == exclude_id:
            continue
        sc = min(min(bm, 60.0) * W_BM, BM_CAP)
        sh, dec, isc = [], 0.0, 0.0
        for c in consts:
            for v in json.loads(cj or "[]"):
                if corpus.num_match(c, v):
                    sh.append(c)
                    if "." in c:  # a shared decimal (an exponent, a density) is a claim signal
                        sc += 5 + min(corpus._ndigits(c), 8) * 0.5
                        dec += 5 + min(corpus._ndigits(c), 8) * 0.5
                    else:  # a shared big integer is usually one computation campaign's data: weak
                        isc += INT_W
                    break
        sc = sc - dec + min(dec, DEC_CAP) + min(isc, INT_CAP)
        pre.append([sc, nid, au, dt_, title, chan, ref, list(dict.fromkeys(sh))])
    pre.sort(key=lambda r: -r[0])
    out = []
    tops = [_trigrams(getbody(r[6])[:TRI_CHARS]) & tri for r in pre[:PHRASE_TOP]]
    common = set()  # boilerplate: a trigram shared with over 25% of the best candidates is template text, not a claim
    if len(tops) >= 8:
        cnt = {}
        for t in tops:
            for g in t:
                cnt[g] = cnt.get(g, 0) + 1
        common = {g for g, k in cnt.items() if k > 0.25 * len(tops)}
    for i, (sc, nid, au, dt_, title, chan, ref, sh) in enumerate(pre):
        if i < PHRASE_TOP:  # trigrams are the slow part: only for the best candidates after bm25 + constants
            ph = sorted(tops[i] - common, key=lambda s: (-len(s), s))
            sc += min(len(ph) * W_TRI, TRI_CAP)
        else:
            ph = []
        out.append(dict(id=nid, author=au, date=dt_, title=title, channel=chan, score=sc, consts=sh, phrases=ph,
                        cited=nid in cites))
    out.sort(key=lambda r: -r["score"])
    return out[:n]


# ---- the same ranking on the unified index (principia/unified.py): notes are records of source `notes`
class Pages:
    """Bodies of notes by (page, id), read from the notes cache pages (memoised parse)."""

    def __init__(self, cache):
        self.cache, self.memo = Path(cache), {}

    def bodies(self, page):
        if page not in self.memo:
            self.memo[page] = {r["id"]: r["body"] for r in page_notes(self.cache, page)}
        return self.memo[page]

    def body(self, ref):
        page, nid = ref
        return self.bodies(page).get(nid, "")


def ustem_terms(ix, text, k=24):
    """The k rarest words of the text (by df in the unified fts vocabulary), rarest first, as fts-folded words."""
    from principia import unified
    ws = list(dict.fromkeys(_words(text)))
    st = unified.stem_words(ws)
    df = ix.vocab_df(set(st.values()))
    scored = sorted((df[st[w]], w) for w in ws if st.get(w) and df.get(st[w]))
    return [w for _, w in scored[:k]]


def earlier(db, text, date, author, n=5, exclude_id=None, pool=200):
    """-> [dict(id, author, date, title, channel, score, consts, phrases, cited)] best earlier notes by other authors."""
    terms = query_terms(db, text)
    if not terms:
        return []
    expr = " OR ".join(f'"{t}"' for t in terms)
    consts = sig_consts(text)
    tri = _trigrams(text[:TRI_CHARS])
    cites = set(re.findall(r"\bn-[0-9a-f]{6,}\b", text or ""))
    rows = db.execute(
        "SELECT n.id,n.author,n.date,n.title,n.channel,n.body,n.consts,-bm25(notes_fts,3.0,1.0) FROM notes_fts "
        "JOIN notes n ON n.rowid=notes_fts.rowid WHERE notes_fts MATCH ? AND n.date < ? AND n.author != ? "
        "ORDER BY bm25(notes_fts,3.0,1.0) LIMIT ?", (expr, date, author, pool)).fetchall()
    # second candidate source: notes holding a long constant of this text (FTS prefix on its first digits), whatever
    # their bm25 rank (a 0.9499555 note must not be lost behind notes that merely share vocabulary)
    have = {r[0] for r in rows}
    for c in sorted(consts, key=len, reverse=True)[:6]:
        digs = c.replace(".", "").lstrip("0")
        if "." in c and len(digs) >= 7:
            rows += [r for r in db.execute(
                "SELECT n.id,n.author,n.date,n.title,n.channel,n.body,n.consts,0.0 FROM notes_fts "
                "JOIN notes n ON n.rowid=notes_fts.rowid WHERE notes_fts MATCH ? AND n.date < ? AND n.author != ? LIMIT 100",
                (f'"{digs[:7]}" *', date, author)) if r[0] not in have]
            have |= {r[0] for r in rows}
    cands = [(nid, au, dt_, title, chan, cj, bm, body) for nid, au, dt_, title, chan, body, cj, bm in rows]
    return _rank(cands, text, consts, n, exclude_id, lambda ref: ref)


def _rank(cands, text, consts, n, exclude_id, getbody):
    """cands: [(id, author, date, title, channel, consts json, bm25, ref)] -> the n best earlier-note dicts.
    Score = bm25 + shared constants + shared rare word-trigrams (bodies via getbody(ref), best candidates only)."""
    tri = _trigrams(text[:TRI_CHARS])
    cites = set(re.findall(r"\bn-[0-9a-f]{6,}\b", text or ""))
    pre = []
    for nid, au, dt_, title, chan, cj, bm, ref in cands:
        if nid == exclude_id:
            continue
        sc = min(min(bm, 60.0) * W_BM, BM_CAP)
        sh, dec, isc = [], 0.0, 0.0
        for c in consts:
            for v in json.loads(cj or "[]"):
                if corpus.num_match(c, v):
                    sh.append(c)
                    if "." in c:  # a shared decimal (an exponent, a density) is a claim signal
                        sc += 5 + min(corpus._ndigits(c), 8) * 0.5
                        dec += 5 + min(corpus._ndigits(c), 8) * 0.5
                    else:  # a shared big integer is usually one computation campaign's data: weak
                        isc += INT_W
                    break
        sc = sc - dec + min(dec, DEC_CAP) + min(isc, INT_CAP)
        pre.append([sc, nid, au, dt_, title, chan, ref, list(dict.fromkeys(sh))])
    pre.sort(key=lambda r: -r[0])
    out = []
    tops = [_trigrams(getbody(r[6])[:TRI_CHARS]) & tri for r in pre[:PHRASE_TOP]]
    common = set()  # boilerplate: a trigram shared with over 25% of the best candidates is template text, not a claim
    if len(tops) >= 8:
        cnt = {}
        for t in tops:
            for g in t:
                cnt[g] = cnt.get(g, 0) + 1
        common = {g for g, k in cnt.items() if k > 0.25 * len(tops)}
    for i, (sc, nid, au, dt_, title, chan, ref, sh) in enumerate(pre):
        if i < PHRASE_TOP:  # trigrams are the slow part: only for the best candidates after bm25 + constants
            ph = sorted(tops[i] - common, key=lambda s: (-len(s), s))
            sc += min(len(ph) * W_TRI, TRI_CAP)
        else:
            ph = []
        out.append(dict(id=nid, author=au, date=dt_, title=title, channel=chan, score=sc, consts=sh, phrases=ph,
                        cited=nid in cites))
    out.sort(key=lambda r: -r["score"])
    return out[:n]


# ---- the same ranking on the unified index (principia/unified.py): notes are records of source `notes`
class Pages:
    """Bodies of notes by (page, id), read from the notes cache pages (memoised parse)."""

    def __init__(self, cache):
        self.cache, self.memo = Path(cache), {}

    def bodies(self, page):
        if page not in self.memo:
            self.memo[page] = {r["id"]: r["body"] for r in page_notes(self.cache, page)}
        return self.memo[page]

    def body(self, ref):
        page, nid = ref
        return self.bodies(page).get(nid, "")


def ustem_terms(ix, text, k=24):
    """The k rarest words of the text (by df in the unified fts vocabulary), rarest first, as fts-folded words."""
    from principia import unified
    ws = list(dict.fromkeys(_words(text)))
    st = unified.stem_words(ws)
    df = ix.vocab_df(set(st.values()))
    pool = [w for _, w in sorted((df[st[w]], w) for w in ws if st.get(w) and df.get(st[w]))[:3 * k]]
    # the pool is cut by df over the whole index; the final order is by df among NOTES (as the old index did)
    scored = sorted((n, w) for w in pool if (n := ix.note_df(unified.fold(w).strip())))
    return [w for _, w in scored[:k]]


def unified_lookup(ix, nid, pages):
    r = ix.note_by_id(nid)
    if not r:
        return None
    rid, au, dt_, title, chan, page = r
    return dict(id=nid, author=au, date=dt_, channel=chan, title=title or "", page=page, body=pages.body((page, nid)))


def earlier_u(ix, pages, text, date, author, n=5, exclude_id=None, pool=200):
    """earlier() on the unified index: best earlier notes by other authors (author/date filtered in the query)."""
    from principia import unified
    terms = ustem_terms(ix, text)
    if not terms:
        return []
    f = {"not_author": author, "before": date}
    consts = sig_consts(text)
    rows = ix.note_rows(" OR ".join(f'"{unified.fold(t).strip()}"' for t in terms), f, pool)
    have = {r[0] for r in rows}
    for c in sorted(consts, key=len, reverse=True)[:6]:
        digs = c.replace(".", "").lstrip("0")
        if "." in c and len(digs) >= 7:
            more = ix.note_rows(f'"{digs[:7]}" *', f, 100)
            rows += [r for r in more if r[0] not in have]
            have |= {r[0] for r in rows}
    cands = [(r[0].split(":", 1)[1], r[1], r[2], r[3], r[4], r[6], r[7], (r[5], r[0].split(":", 1)[1])) for r in rows]
    return _rank(cands, text, consts, n, exclude_id, pages.body)


def lookup(db, nid):
    r = db.execute("SELECT id,author,date,channel,title,body FROM notes WHERE id=?", (nid,)).fetchone()
    return dict(zip(("id", "author", "date", "channel", "title", "body"), r)) if r else None


FALLBACK_HITS = 20


def _fallback_queries(title, body):
    """Two short AND-queries for the server search: the note's title words, and its most frequent long body words."""
    tw = [w for w in dict.fromkeys(_words(title)) if len(w) >= 5][:4]
    cnt = {}
    for w in _words(body):
        if len(w) >= 6:
            cnt[w] = cnt.get(w, 0) + 1
    bw = [w for w, _ in sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0]))[:5]]
    return [" ".join(q) for q in (tw, bw[:3], bw[:2]) if q]


def save_single(cache, d):
    """Save one fetched note (api.note dict) as <cache>/_single/<n-id>.md (page-shaped, for incremental indexing)."""
    if not re.fullmatch(r"n-[0-9a-f]{6,}", d.get("id") or ""):
        return
    dt_ = time.strftime("%Y-%m-%d %H:%M", time.gmtime((d.get("created_at") or 0) / 1000))
    f = Path(cache) / SINGLE / f"{d['id']}.md"
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(f"<!--channel:{d.get('channel') or ''}-->\n## {d.get('title') or ''}\n\n"
                 f"<a id=\"{d['id']}\"></a>*{dt_} UTC · @{d.get('author') or ''}*\n\n{d.get('body') or ''}\n", encoding="utf-8")


def fallback_rows(nid, n=5, cache=None, out=None, engine="unified"):
    """No local notes pages: the server-side notes search finds up to ~20 candidates, only the bodies not yet in the
    side cache are fetched (one GET per hit) and saved to <cache>/_single, and the index (those singles, refreshed
    incrementally) is scored by earlier(). Repeat queries are faster and fuller. -> (me, rows) or (None, [])."""
    from principia import api
    cache = Path(cache or cache_dir())
    have = lambda i: (cache / SINGLE / f"{i}.md").exists()  # noqa: E731
    me = api.note(nid)
    if not me or not me.get("body"):
        return None, []
    save_single(cache, me)
    hits = {}
    for q in _fallback_queries(me.get("title") or "", me["body"]):
        for h in (api.notes_search(q, limit=10) or {}).get("notes") or []:
            hits.setdefault(h["id"], h)
        if len(hits) >= FALLBACK_HITS:
            break
    for hid in list(hits)[:FALLBACK_HITS]:
        if hid != nid and not have(hid):
            d = api.note(hid)
            if d and d.get("body"):
                save_single(cache, d)
    if engine != "old" and (ix := unified_index(cache, log=lambda *_: None)):
        try:
            pages = Pages(cache)
            r = unified_lookup(ix, nid, pages)
            rows = earlier_u(ix, pages, r["title"] + "\n" + r["body"], r["date"], r["author"], n, exclude_id=nid) if r else []
        finally:
            ix.close()
        return (dict(id=nid, date=r["date"], author=r["author"]) if r else None), rows
    db = ensure(cache, out, log=lambda *_: None)
    try:
        r = lookup(db, nid)
        rows = earlier(db, r["title"] + "\n" + r["body"], r["date"], r["author"], n, exclude_id=nid) if r else []
    finally:
        db.close()
    return (dict(id=nid, date=r["date"], author=r["author"]) if r else None), rows


def refresh_cache(cache=None, force=False, log=print, now=None):
    """Cheap freshness: if the last listing check is older than REFRESH_AFTER, ONE channels-listing request, then fetch
    only the pages notefetch.stale() flags (its own scan logic). Offline: one line, no error. -> pages fetched or None."""
    from principia import notefetch
    cache = Path(cache or cache_dir())
    if Path(notefetch.CACHE) != cache:
        return None  # custom cache dir: not ours to refresh
    stamp = cache / ".listing_checked"
    now = time.time() if now is None else now
    try:
        if not force and now - float(stamp.read_text()) < REFRESH_AFTER:
            return None
    except (OSError, ValueError):
        pass
    try:
        chs = notefetch.channels(refresh=True)
        idx = notefetch.load_index()
        n = 0
        for c in notefetch.scan_order(chs):
            if n >= MAX_REFRESH_PAGES:
                break
            if notefetch.stale(c, idx):
                notefetch.fetch_page(c["slug"], idx, notefetch.page_key(c))
                n += 1
        notefetch.save_index(idx)
        stamp.parent.mkdir(parents=True, exist_ok=True)
        stamp.write_text(str(now))
    except Exception as e:  # noqa: BLE001
        log(f"prior: notes cache refresh skipped ({type(e).__name__}); using the cache as is")
        return None
    if n:
        log(f"prior: refreshed {n} notes page(s) from the server")
    return n


class _SafePages(Pages):
    """Pages whose missing or unreadable pages give empty bodies (a fresh clone has only snapshot metadata)."""

    def bodies(self, page):
        try:
            return super().bodies(page)
        except Exception:  # noqa: BLE001
            self.memo[page] = {}
            return {}


def show_text(text, n=5, out=print, engine=None):
    """The "in the project:" section for free text: the best project notes by anyone, any date (unified index only)."""
    engine = engine or os.environ.get("PRINCIPIA_PRIOR_ENGINE") or "unified"
    ix = unified_index(log=lambda m: print(m, file=sys.stderr)) if engine != "old" else None
    if not ix:
        out("in the project: (needs the unified index: ./p lit index --build)")
        return []
    try:
        rows = earlier_u(ix, _SafePages(cache_dir()), text, None, None, n)
    finally:
        ix.close()
    out(f"in the project: (project notes by anyone, top {n}" +
        ("" if have_local() else "; titles and key terms only, ./p notes scan adds the bodies") + ")")
    for r in rows:
        out(f"[{r['score']:5.1f}] {r['id']} @{r['author']} {r['date']} {r['title'][:90]}")
        if r["consts"]:
            out(f"        - shared constants: {', '.join(r['consts'][:6])}")
        if r["phrases"]:
            out(f"        - shared phrases: {'; '.join(r['phrases'][:4])}")
    if not rows:
        out("(none)")
    return rows


def have_local(cache=None):
    """True when whole notes pages are cached (the fallback's single-note side cache does not count)."""
    cache = Path(cache or cache_dir())
    return cache.is_dir() and any(cache.glob("*.md"))


def unified_index(cache=None, log=print):
    """Index handle on the unified index with its notes source refreshed (page by page); None when no unified index
    is built (then the caller falls back to the old internal.sqlite engine)."""
    from principia import unified
    path = unified.db_path()
    if not unified.available(path):
        return None
    if unified.notes_stale(path, cache):
        unified.build(path, only=["notes"], log=log)
    return unified.Index(path)


def show(nid, n=5, out=print, refresh=True, engine=None):
    """Print the "earlier in project:" section for a note id. Returns the rows.
    engine: "unified" (default; the unified index, falling back to old when none is built) or "old" (internal.sqlite)."""
    engine = engine or os.environ.get("PRINCIPIA_PRIOR_ENGINE") or "unified"
    fb = not have_local()
    if fb:
        me, rows = fallback_rows(nid, n, engine=engine)
        if not me:
            out("earlier in project: (note not found on the server)")
            return []
        out(f"earlier in project (FALLBACK: no local notes pages, server search + top-{FALLBACK_HITS} hits, saved to "
            "the side cache; ./p notes scan builds the full index):")
    else:
        if refresh:
            refresh_cache(log=lambda m: print(m, file=sys.stderr))
        ix = unified_index(log=lambda m: print(m, file=sys.stderr)) if engine != "old" else None
        if ix:
            try:
                pages = Pages(cache_dir())
                me = unified_lookup(ix, nid, pages)
                if not me:
                    out("earlier in project: (note not in the local cache; run ./p notes scan)")
                    return []
                rows = earlier_u(ix, pages, me["title"] + "\n" + me["body"], me["date"], me["author"], n, exclude_id=nid)
            finally:
                ix.close()
        else:
            db = ensure()
            try:
                me = lookup(db, nid)
                if not me:
                    out("earlier in project: (note not in the local cache; run ./p notes scan)")
                    return []
                rows = earlier(db, me["title"] + "\n" + me["body"], me["date"], me["author"], n, exclude_id=nid)
            finally:
                db.close()
        out(f"earlier in project: (other authors before {me['date']} UTC, top {n})")
        try:
            from principia import notefetch
            out(notefetch.staleness_line(cache=str(cache_dir())))
        except Exception:  # noqa: BLE001
            pass
    for r in rows:
        out(f"[{r['score']:5.1f}] {r['id']} @{r['author']} {r['date']} {r['title'][:90]}" + ("  (cited)" if r["cited"] else ""))
        if r["consts"]:
            out(f"        - shared constants: {', '.join(r['consts'][:6])}")
        if r["phrases"]:
            out(f"        - shared phrases: {'; '.join(r['phrases'][:4])}")
    if not rows:
        out("(none)")
    return rows


COLS = ["note", "author", "date", "title", "earlier", "e_author", "e_date", "e_title", "score", "cited", "consts", "phrases",
        "first", "f_author", "f_date", "f_score", "earliest5"]
FIRST_FRAC, FIRST_MIN = 0.4, 12.0  # or sharing a decimal constant of >= 8 digits;  # "first" = earliest of the top 20 whose score is >= max(FIRST_MIN, FIRST_FRAC*best)


def _clean(v):
    return str(v).replace("\t", " ").replace("\n", " ")


def sweep(out_path, since=None, limit=None, channel="findings", rebuild=False, cache=None, db_file=None, log=print,
          engine="unified"):
    """Best earlier-other-author match for every note of the channel (findings by default); resumable via the TSV."""
    ix = unified_index(cache, log=log) if engine != "old" else None
    if ix:
        pages = Pages(cache or cache_dir())
        rx = re.compile(channel)
        rows = [r for r in ix.db.execute(
            "SELECT id, json_extract(authors,'$[0]'), json_extract(extra,'$.dt'), json_extract(extra,'$.channel'), title, "
            "json_extract(extra,'$.page') FROM records WHERE source='notes' ORDER BY json_extract(extra,'$.dt')")
            if rx.match(r[3] or "") and (not since or r[2] >= since)]
        notes = [(r[0].split(":", 1)[1], r[1], r[2], r[3], r[4], pages.body((r[5], r[0].split(":", 1)[1]))) for r in rows]
        search = lambda nid, au, dt_, title, body: earlier_u(ix, pages, title + "\n" + body, dt_, au, 20, exclude_id=nid)  # noqa: E731
        close = ix.close
    else:
        db = ensure(cache, db_file, rebuild, log=log)
        rx = re.compile(channel)
        notes = [r for r in db.execute("SELECT id,author,date,channel,title,body FROM notes ORDER BY date") if rx.match(r[3])
                 and (not since or r[2] >= since)]
        search = lambda nid, au, dt_, title, body: earlier(db, title + "\n" + body, dt_, au, 20, exclude_id=nid)  # noqa: E731
        close = db.close
    done = set()
    if os.path.exists(out_path):
        with open(out_path) as f:
            done = {l.split("\t", 1)[0] for l in f.read().splitlines()[1:] if l}
    new = not os.path.exists(out_path) or os.path.getsize(out_path) == 0
    if limit:
        notes = notes[:limit]
    t0, k, nrows = time.time(), 0, 0
    with open(out_path, "a") as f:
        if new:
            f.write("\t".join(COLS) + "\n")
        for nid, au, dt_, ch, title, body in notes:
            if nid in done:
                continue
            k += 1
            top = search(nid, au, dt_, title, body)
            best = top[0] if top else None
            if best:
                strong = [r for r in top if r["score"] >= min(best["score"], max(FIRST_MIN, FIRST_FRAC * best["score"]))
                          or any(len(c.replace(".", "")) >= 8 and "." in c for c in r["consts"])]
                first = min(strong, key=lambda r: r["date"])
                e5 = " ".join(f"{r['id']}@{r['author']}:{r['date'][:10]}" for r in sorted(strong, key=lambda r: r["date"])[:5])
                row = [nid, au, dt_, title[:100], best["id"], best["author"], best["date"], best["title"][:100],
                       f"{best['score']:.1f}", "yes" if best["cited"] else "no", ",".join(best["consts"][:6]),
                       "; ".join(best["phrases"][:3]),
                       first["id"], first["author"], first["date"], f"{first['score']:.1f}", e5]
            else:
                row = [nid, au, dt_, title[:100]] + [""] * 4 + ["0.0"] + [""] * 8
            f.write("\t".join(_clean(x) for x in row) + "\n")
            f.flush()
            nrows += 1
            if k % 500 == 0:
                log(f"  internal sweep {k}/{len(notes)} {time.time() - t0:.0f}s")
    close()
    log(f"internal sweep: {nrows} new row(s) ({len(done)} already done) -> {out_path}")
    return nrows


def main(argv):
    o = dict(since=None, limit=None, out=str(paths.ROOT / "work" / "prior-sweep" / "internal.tsv"), channel="findings",
             rebuild=False, engine=os.environ.get("PRINCIPIA_PRIOR_ENGINE") or "unified")
    it = iter(argv)
    for a in it:
        if a == "--since":
            o["since"] = next(it, None)
        elif a == "--limit":
            o["limit"] = int(next(it, 0)) or None
        elif a == "--out":
            o["out"] = next(it)
        elif a == "--channel":
            o["channel"] = next(it)
        elif a == "--rebuild":
            o["rebuild"] = True
        elif a == "--engine":
            o["engine"] = next(it, "unified")
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        elif a != "--internal-sweep":
            print(f"prior --internal-sweep: unknown argument {a}", file=sys.stderr)
            return 2
    os.makedirs(os.path.dirname(o["out"]) or ".", exist_ok=True)
    sweep(o["out"], o["since"], o["limit"], o["channel"], o["rebuild"], engine=o["engine"])
    return 0
