"""Prototype: per-field BM25 (each field its own length normalisation) vs FTS5's whole-row bm25, on the corpus eval rows.

Re-ranks `lit corpus` (source=corpus, kind=work) with rec_scores replaced by sum_f w_f * bm25_f over in-memory per-field
FTS5 tables (title = bare paper title, abstract = stored text, statements = the paper's statement records, tags).
Everything else (body term, phrase bonus, decimals, quality weight, demotion, status pins, collapse) is the live code.
Usage: python -I bm25f.py <repo> <unified.sqlite> <queries.jsonl> [W_TITLE W_ABS W_STMT]
"""
import json, sqlite3, sys
sys.path.insert(0, sys.argv[1])
from principia import unified

DB, QF = sys.argv[2], sys.argv[3]
W = tuple(float(x) for x in sys.argv[4:7]) if len(sys.argv) >= 7 else (3.0, 1.0, 1.5)

src = sqlite3.connect(f"file:{DB}?mode=ro", uri=True)
mem = sqlite3.connect(":memory:")
for f in ("title", "abs", "stmt"):
    mem.execute(f"CREATE VIRTUAL TABLE {f} USING fts5(x, tokenize='porter unicode61')")
stm = {}
for parent, text in src.execute("SELECT parent, text FROM records WHERE source='corpus' AND kind='statement'"):
    stm.setdefault(parent, []).append(text or "")
n = 0
for rowid, rid, title, text, tags in src.execute("SELECT rowid, id, title, text, tags FROM records WHERE source='corpus' AND kind='work'"):
    bare = unified.paper_title({"title": title, "source": "corpus"})
    au = title.split("(")[0]  # authors stay findable: in the title field, as today
    mem.execute("INSERT INTO title(rowid,x) VALUES(?,?)", (rowid, unified.fold(bare + " " + au)))
    mem.execute("INSERT INTO abs(rowid,x) VALUES(?,?)", (rowid, unified.fold(text or "")))
    if stm.get(rid):
        mem.execute("INSERT INTO stmt(rowid,x) VALUES(?,?)", (rowid, unified.fold("\n".join(stm[rid]))))
    n += 1


class FieldIndex(unified.Index):
    def rec_scores(self, terms, f, limit, hq=False):
        base = super().rec_scores(terms, f, limit, hq)  # the same candidate pool...
        expr = unified.match_expr(terms)
        out = {}
        for tab, w in zip(("title", "abs", "stmt"), W):
            for rowid, s in mem.execute(f"SELECT rowid, -bm25({tab}) FROM {tab} WHERE {tab} MATCH ?", (expr,)):
                out[rowid] = out.get(rowid, 0.0) + w * s
        # ...re-scored per field (pool members with no per-field match keep 0)
        return {r: out.get(r, 0.0) for r in set(base) | set(sorted(out, key=lambda r: -out[r])[:limit])}


def rank(hits, expect):
    ex = [e.lower() for e in expect]
    for i, h in enumerate(hits, 1):
        ident = " | ".join(str(h.get(k) or "") for k in ("title", "id", "doi", "arxiv", "url")).lower()
        if any(e in ident for e in ex):
            return i
    return 0


qs = [json.loads(l) for l in open(QF) if l.strip() and not l.startswith("#")] if QF != "/dev/null" else []
qs = [q for q in qs if q["source_scope"] == "corpus" and q.get("expect") and not q.get("args")]
A, B = unified.Index(DB), FieldIndex(DB)
res = []
for q in qs:
    f = {"source": "corpus", "kind": "work"}
    ra, rb = rank(A.search(q["query"], 10, f), q["expect"]), rank(B.search(q["query"], 10, f), q["expect"])
    res.append((ra, rb, q["query"]))
if not res: A, B = A, B
mrr = lambda rs: sum(1 / r for r in rs if r) / len(rs)
if res: print(f"corpus queries: {len(res)}  works indexed per field: {n}  weights title/abs/stmt {W}")
if res: print(f"MRR whole-row bm25 {mrr([r[0] for r in res]):.3f}   per-field bm25 {mrr([r[1] for r in res]):.3f}")
if res: print(f"hit@1 {sum(r[0] == 1 for r in res)} -> {sum(r[1] == 1 for r in res)};  misses {sum(r[0] == 0 for r in res)} -> {sum(r[1] == 0 for r in res)}")
import hashlib
for h in "AB":
    sub = [r for r in res if ("A" if hashlib.sha1(r[2].encode()).digest()[0] % 2 == 0 else "B") == h]
    if sub: print(f"half {h} ({len(sub)}): MRR {mrr([r[0] for r in sub]):.3f} -> {mrr([r[1] for r in sub]):.3f}")
for ra, rb, q in res:
    if ra != rb:
        print(f"  {ra:2d} -> {rb:2d}  {q[:90]}")
