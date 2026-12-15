"""corpus_fts: SQLite FTS5 index over the prior-art records AND the paper bodies (work/library/<key>/text.txt).

  principia lit corpus --build-fts      build / refresh work/corpus/fts.sqlite (incremental by file mtime)

Local only, never pushed (paper text). Tables: records (key, citation, year, refereed, title, abstract, statements,
library_key), rec_fts (FTS5 over title/abstract/statements, porter), body_fts (FTS5 over ~1500-char chunks of each
text.txt, porter), files (library_key, mtime_ns, size: what is already chunked), meta.
Path: $PRINCIPIA_CORPUS_FTS, else fts.sqlite next to the index (so a test index never sees the real one).
"""
import json
import os
import re
import sqlite3
import sys
import time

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
    p = os.environ.get("PRINCIPIA_CORPUS_FTS")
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


def build(index_path, library, out_path, log=print, enrich=None):
    """Refresh the FTS database. Returns dict(records, files_new, files_removed, chunks, seconds)."""
    t0 = time.time()
    index_path, library = str(index_path), str(library)
    out_path = str(out_path)
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    db = sqlite3.connect(out_path)
    db.executescript(SCHEMA)
    ist = os.stat(index_path)
    sig = f"{ist.st_mtime_ns}:{ist.st_size}"
    old = db.execute("SELECT v FROM meta WHERE k='index'").fetchone()
    nrec = db.execute("SELECT count(*) FROM records").fetchone()[0]
    if not old or old[0] != sig or not nrec or enrich:
        db.execute("DELETE FROM records")
        db.execute("DELETE FROM rec_fts")
        for i, r in enumerate(read_records(index_path), 1):
            if enrich:
                r = enrich(r)
            st = "\n".join(s.get("text") or "" for s in r.get("statements") or [])
            db.execute("INSERT INTO records VALUES(?,?,?,?,?,?,?,?,?)",
                       (i, r.get("key"), r.get("citation"), r.get("year"), r.get("refereed"), r.get("citation") or "",
                        r.get("abstract") or "", st, r.get("library_key")))
            db.execute("INSERT INTO rec_fts(rowid,title,abstract,statements) VALUES(?,?,?,?)",
                       (i, r.get("citation") or "", r.get("abstract") or "", st))
        db.execute("INSERT OR REPLACE INTO meta VALUES('index',?)", (sig,))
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
            text = open(p, encoding="utf-8", errors="replace").read()
        except OSError:
            continue
        for n, c in enumerate(chunk_text(text)):
            db.execute("INSERT INTO body_fts(lk,n,text) VALUES(?,?,?)", (lk, n, c))
            nch += 1
        db.execute("INSERT OR REPLACE INTO files VALUES(?,?,?)", (lk, m, s))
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
