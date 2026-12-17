"""Does FTS5 bm25 normalise by whole-row length (not per column)? Two rows, same title, one with a long unrelated text."""
import sqlite3
d = sqlite3.connect(":memory:")
d.execute("CREATE VIRTUAL TABLE t USING fts5(title, text)")
d.execute("INSERT INTO t VALUES('density bounds for the problem', 'short')")
d.execute("INSERT INTO t VALUES('density bounds for the problem', ?)", (" ".join(["filler%d" % i for i in range(3000)]),))
for i in range(50):
    d.execute("INSERT INTO t VALUES('other title words', 'some text here')")
for w in ((1, 0), (3, 1), (10, 0)):
    print("weights", w, [round(-s, 3) for (s,) in d.execute("SELECT bm25(t,?,?) FROM t WHERE t MATCH 'density' ORDER BY rowid", w)])
