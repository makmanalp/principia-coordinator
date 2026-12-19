"""corpus_fts: SQLite FTS5 index over the prior-art records AND the paper bodies (work/library/<key>/text.txt).

  principia lit corpus --build-fts      build / refresh work/corpus/fts.sqlite (incremental by file mtime)

Local only, never pushed (paper text). Tables: records (key, citation, year, refereed, title, abstract, statements,
library_key), rec_fts (FTS5 over title/abstract/statements, porter), body_fts (FTS5 over ~1500-char chunks of each
text.txt, porter), files (library_key, mtime_ns, size: what is already chunked), meta.
Path: $PRINCIPIA_CORPUS_FTS, else fts.sqlite next to the index (so a test index never sees the real one).
"""
import pathlib
import hashlib
import json
import os
import re
import shutil
import sqlite3
import sys
import time
from principia import flags

CHUNK, OVERLAP = 1500, 200
W_TITLE, W_ABS, W_STMT, W_BODY = 3.0, 1.0, 1.5, 0.5
SCHEMA = """
CREATE TABLE IF NOT EXISTS records(rowid INTEGER PRIMARY KEY, key TEXT UNIQUE, citation TEXT, year INT, refereed TEXT,
  title TEXT, abstract TEXT, statements TEXT, library_key TEXT);
CREATE VIRTUAL TABLE IF NOT EXISTS rec_fts USING fts5(title, abstract, statements, tokenize='porter unicode61');
CREATE VIRTUAL TABLE IF NOT EXISTS body_fts USING fts5(lk UNINDEXED, n UNINDEXED, text, tokenize='porter unicode61');
CREATE INDEX IF NOT EXISTS rec_lk ON records(library_key);
CREATE TABLE IF NOT EXISTS files(lk TEXT PRIMARY KEY, mtime_ns INT, size INT);
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
"""


def fts_path(index_path):
    p = flags.get("PRINCIPIA_CORPUS_FTS")
    from pathlib import Path
    return Path(p) if p else Path(index_path).with_name("fts.sqlite")


def chunk_text(text, size=CHUNK, overlap=OVERLAP):
    """Paragraph-packed chunks of about `size` characters; each chunk starts with the tail of the previous one."""
    paras = [" ".join(p.split()) for p in re.split(r"\n\s*\n", text or "")]
    pieces = []
    for p in paras:
        while len(p) > size * 1.5:  # a wall of text: cut at a sentence/space boundary
            cut = max(p.rfind(". ", 0, size), p.rfind(" ", 0, size))
            cut = cut if cut > size // 2 else size
            pieces.append(p[:cut + 1].strip())
            p = p[cut + 1:].strip()
        if p:
            pieces.append(p)
    out, cur = [], ""
    for p in pieces:
        if cur and len(cur) + len(p) > size:
            out.append(cur)
            tail = cur[-overlap:]
            tail = tail[tail.find(" ") + 1:] if " " in tail else tail
            cur = tail
        cur = (cur + " " + p).strip()
    if cur and (not out or len(cur) > overlap):
        out.append(cur)
    return out


def read_records(index_path):
    with open(index_path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                try:
                    yield json.loads(line)
                except ValueError:
                    pass


_SIGC = {}


def _sha_file(path):
    """sha256 of a file's bytes ('' when absent); cached per process by (path, mtime_ns, size)."""
    if not path or not os.path.isfile(path):
        return ""
    st = os.stat(path)
    k = (str(path), st.st_mtime_ns, st.st_size)
    if k not in _SIGC:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for blk in iter(lambda: f.read(1 << 20), b""):
                h.update(blk)
        _SIGC[k] = h.hexdigest()
    return _SIGC[k]


def _lib_sig(library):
    """Cheap signature of the library: hash of sorted (key, size, mtime_ns) of the text.txt files."""
    h = hashlib.sha256()
    if library and os.path.isdir(library):
        for d in sorted(os.listdir(library)):
            try:
                st = os.stat(os.path.join(library, d, "text.txt"))
            except OSError:
                continue
            h.update(f"{d}\0{st.st_size}\0{st.st_mtime_ns}\n".encode())
    return h.hexdigest()


def signature(index_path, library, cards_path=None):
    """Content signature of everything the index is built from: dict(index, cards, library) of hex digests."""
    sig = dict(index=_sha_file(index_path), cards=_sha_file(cards_path), library=_lib_sig(library))
    from principia import latex_stmts

    sp = latex_stmts.store_path(index_path)
    if sp and sp.is_file():  # only when present, so databases built before the store existed keep matching
        sig["latex"] = _sha_file(sp)
    return sig


def stored_signature(db_path):
    """The signature stored in the database's meta table (None when the database or the entry is missing)."""
    if not os.path.isfile(db_path):
        return None
    try:
        db = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
        try:
            row = db.execute("SELECT v FROM meta WHERE k='sig'").fetchone()
        finally:
            db.close()
        return json.loads(row[0]) if row else None
    except (sqlite3.Error, ValueError):
        return None


class LockBusy(Exception):
    pass


def build_locked(index_path, library, out_path, sig, log=print, enrich=None, wait=120.0):
    """Build under an flock on <out>.lock into <out>.tmp-<pid> (a copy of the current db, so the incremental path
    works), then os.replace. Raises LockBusy when the lock is not free within `wait` seconds. Skips the build when
    another process finished a fresh one while we waited. Returns build()'s dict, or None when skipped."""
    import fcntl
    out_path = str(out_path)
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path + ".lock", "a") as lf:
        t0 = time.time()
        waited = False
        while True:
            try:
                fcntl.flock(lf, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                waited = True
                if time.time() - t0 >= wait:
                    raise LockBusy(out_path)
                time.sleep(0.1)
        if waited and stored_signature(out_path) == sig:
            return None
        tmp = f"{out_path}.tmp-{os.getpid()}"
        try:
            if os.path.isfile(out_path):
                shutil.copyfile(out_path, tmp)
            res = build(index_path, library, tmp, log=log, enrich=enrich, sig=sig)
            os.replace(tmp, out_path)
            return res
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)


def build(index_path, library, out_path, log=print, enrich=None, sig=None):
    """Refresh the FTS database. Returns dict(records, files_new, files_removed, chunks, seconds)."""
    t0 = time.time()
    index_path, library = str(index_path), str(library)
    out_path = str(out_path)
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    db = sqlite3.connect(out_path)
    db.executescript(SCHEMA)
    ist = os.stat(index_path)
    isig = f"{ist.st_mtime_ns}:{ist.st_size}"
    old = db.execute("SELECT v FROM meta WHERE k='index'").fetchone()
    nrec = db.execute("SELECT count(*) FROM records").fetchone()[0]
    if not old or old[0] != isig or not nrec or enrich:
        db.execute("DELETE FROM records")
        db.execute("DELETE FROM rec_fts")
        from principia import latex_stmts

        for i, r in enumerate(latex_stmts.overlay(read_records(index_path), latex_stmts.store_path(index_path)), 1):
            if enrich:
                r = enrich(r)
            st = "\n".join(s.get("text") or "" for s in r.get("statements") or [])
            db.execute("INSERT INTO records VALUES(?,?,?,?,?,?,?,?,?)",
                       (i, r.get("key"), r.get("citation"), r.get("year"), r.get("refereed"), r.get("citation") or "",
                        r.get("abstract") or "", st, r.get("library_key")))
            db.execute("INSERT INTO rec_fts(rowid,title,abstract,statements) VALUES(?,?,?,?)",
                       (i, r.get("citation") or "", r.get("abstract") or "", st))
        db.execute("INSERT OR REPLACE INTO meta VALUES('index',?)", (isig,))
        nrec = db.execute("SELECT count(*) FROM records").fetchone()[0]
    have = {lk: (m, s) for lk, m, s in db.execute("SELECT lk,mtime_ns,size FROM files")}
    lib = {}
    if os.path.isdir(library):
        for d in sorted(os.listdir(library)):
            p = os.path.join(library, d, "text.txt")
            if os.path.isfile(p):
                s = os.stat(p)
                lib[d] = (p, s.st_mtime_ns, s.st_size)
    gone = [lk for lk in have if lk not in lib]
    for lk in gone:
        db.execute("DELETE FROM body_fts WHERE lk=?", (lk,))
        db.execute("DELETE FROM files WHERE lk=?", (lk,))
    new = [lk for lk, (p, m, s) in lib.items() if have.get(lk) != (m, s)]
    nch = 0
    for lk in new:
        p, m, s = lib[lk]
        db.execute("DELETE FROM body_fts WHERE lk=?", (lk,))
        try:
            text = pathlib.Path(p).read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for n, c in enumerate(chunk_text(text)):
            db.execute("INSERT INTO body_fts(lk,n,text) VALUES(?,?,?)", (lk, n, c))
            nch += 1
        db.execute("INSERT OR REPLACE INTO files VALUES(?,?,?)", (lk, m, s))
    if sig is not None:
        db.execute("INSERT OR REPLACE INTO meta VALUES('sig',?)", (json.dumps(sig, sort_keys=True),))
    db.commit()
    if new or gone:
        db.execute("INSERT INTO body_fts(body_fts) VALUES('optimize')")
        db.commit()
    db.close()
    res = dict(records=nrec, files_new=len(new), files_removed=len(gone), chunks=nch, seconds=round(time.time() - t0, 1))
    log(f"fts: {out_path}: {res['records']} records; {len(new)} text file(s) (re)chunked ({nch} chunks), "
        f"{len(gone)} removed, {res['seconds']}s")
    return res


class Fts:
    """Read side: weighted bm25 over the records plus a lower-weight best body chunk per paper."""
    MAXTERMS = 16
    BODYTERMS = 6  # body chunks: only the rarest terms (a body query over every common word is ~10x slower)

    def __init__(self, path):
        self.db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)

    def __del__(self):  # no leaked read-only connection when a cache replaces or drops this object
        try:
            self.db.close()
        except Exception:  # noqa: BLE001
            pass

    @staticmethod
    def match_expr(terms, phrase=False):
        qs = []
        for t in terms:
            t = t.replace('"', " ").strip()
            if t:
                qs.append('"' + t + '"')
        if not qs:
            return ""
        return '"' + " ".join(t.strip('"') for t in qs) + '"' if phrase else " OR ".join(qs)

    def search(self, terms, phrase_terms=None, limit=200, body_terms=None):
        """-> {library_key_or_record_key: dict(rec=float, body=float, chunk=str, phrase=bool)} keyed by record key."""
        terms = list(terms)[:self.MAXTERMS]
        expr = self.match_expr(terms)
        res = {}
        if not expr:
            return res
        try:
            for key, sc in self.db.execute(
                    "SELECT r.key, -bm25(rec_fts,?,?,?) FROM rec_fts JOIN records r ON r.rowid=rec_fts.rowid "
                    "WHERE rec_fts MATCH ? ORDER BY bm25(rec_fts,?,?,?) LIMIT ?",
                    (W_TITLE, W_ABS, W_STMT, expr, W_TITLE, W_ABS, W_STMT, limit)):
                res.setdefault(key, dict(rec=0.0, body=0.0, chunk="", phrase=False))["rec"] = sc
            seen = set()
            bexpr = self.match_expr(list(body_terms)[:self.BODYTERMS]) if body_terms else expr
            for lk, sc, text in self.db.execute(
                    "SELECT lk, -bm25(body_fts), text FROM body_fts WHERE body_fts MATCH ? ORDER BY bm25(body_fts) LIMIT ?",
                    (bexpr, limit * 3)):
                if lk in seen:
                    continue
                seen.add(lk)
                for (key,) in self.db.execute("SELECT key FROM records WHERE library_key=?", (lk,)):
                    res.setdefault(key, dict(rec=0.0, body=0.0, chunk="", phrase=False)).update(body=sc, chunk=text)
            if phrase_terms and len(phrase_terms) > 1:
                pe = self.match_expr(phrase_terms, phrase=True)
                for (key,) in self.db.execute(
                        "SELECT r.key FROM rec_fts JOIN records r ON r.rowid=rec_fts.rowid WHERE rec_fts MATCH ?", (pe,)):
                    res.setdefault(key, dict(rec=0.0, body=0.0, chunk="", phrase=False))["phrase"] = True
        except sqlite3.OperationalError:
            return {}
        return res

    def close(self):
        self.db.close()


def main(index_path, library, argv=None):
    build(index_path, library, fts_path(index_path))
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:3]))
