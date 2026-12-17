"""Prototype: the same columns and weights, but statistics (idf, avgdl) computed over the formal population only.
Where does fc collatz_conjecture rank for plain-English queries, whole-index bm25 vs formal-only bm25?"""
import sqlite3, sys
sys.path.insert(0, sys.argv[1])
from principia import unified
src = sqlite3.connect(f"file:{sys.argv[2]}?mode=ro", uri=True)
print("df(collatz): all", src.execute("SELECT doc FROM fts_voc WHERE term='collatz'").fetchone()[0],
      " formal", src.execute("SELECT count(*) FROM fts JOIN records r ON r.rowid=fts.rowid WHERE fts MATCH 'collatz' AND r.kind='formal'").fetchone()[0],
      " of", src.execute("SELECT count(*) FROM records").fetchone()[0], "/", src.execute("SELECT count(*) FROM records WHERE kind='formal'").fetchone()[0])
mem = sqlite3.connect(":memory:")
mem.execute("CREATE VIRTUAL TABLE f USING fts5(title, text, tags, tokenize='porter unicode61')")
ids = {}
for rowid, rid, title, text, extra, src_ in src.execute("SELECT rowid, id, title, text, json_extract(extra,'$.module'), source FROM records WHERE kind='formal'"):
    t = title + " " + unified.lean_extra(title.split(":")[-1])
    mem.execute("INSERT INTO f(rowid,title,text,tags) VALUES(?,?,?,?)", (rowid, unified.fold(t), unified.fold(text or ""),
                unified.fold(unified.path_words(extra or rid.split(":", 1)[-1]))))
    ids[rowid] = rid
want = "fc:FormalConjectures/Wikipedia/CollatzConjecture.lean:collatz_conjecture"
ix = unified.Index(sys.argv[2])
for q in ("Collatz conjecture every orbit reaches one", "Collatz conjecture", "every positive integer eventually reaches 1 under the Collatz map"):
    terms = unified.terms_of(q)
    a = [h["id"] for h in ix.search(q, 50, {"kind": "formal"})]
    b = [ids[r] for (r,) in mem.execute("SELECT rowid FROM f WHERE f MATCH ? ORDER BY bm25(f,3,1,0.5) LIMIT 50", (unified.match_expr(terms),))]
    rk = lambda L: (L.index(want) + 1) if want in L else ">50"
    print(f"rank whole-index {rk(a)!s:>4}  formal-only {rk(b)!s:>4}  {q}")
