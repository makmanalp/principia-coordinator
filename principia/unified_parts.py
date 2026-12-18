"""Partitioned index (P1 of work/lit-design/ARCH-REVIEW-2026-12-17.md), automatic when the index holds the tables (PRINCIPIA_INDEX=v2|v1 forces either; `prior` claim searches use v1, see enabled()).

The one `fts` table gives every record the same idf and normalises scores by the length of the *whole* row, so long full
texts, 34k Lean declarations and 25k notes distort each other. Here each population has its own FTS5 table per field
(title, text, stmt, tags, num): every table has its own idf and its own average length, and a field is normalised by its
own length only. Scores are summed with the usual field weights and merged across populations (see MERGE).

  populations   paper (corpus/ccc works) | web (other works: oam, pa) | stmt (statements) | formal (Lean decls, files)
                | note (our notes; text chunked like memos) | file (other internal files)
  fields        title | text | stmt (a paper's own statements, aggregated: a field of its own, never in its text row) |
                tags | num (numeric tokens, principia/numtok.py)

Build: `./p lit index --rebuild --parts` (the old `fts` stays; a build without the flag leaves no pt_* tables and the flag
is then ignored at search time). Search: used by default when the index holds the tables (meta parts=1); PRINCIPIA_INDEX=v1 (or `--index v1`) turns it off.
"""
import contextlib
import math
import os
import re
import sqlite3

from principia import numtok

POPS = ("paper", "web", "stmt", "formal", "note", "file")
FIELDS = ("title", "text", "stmt", "tags", "num")
CHUNK, OVERLAP = 1500, 200
STMT_MAX = 20000       # characters of a paper's statements in its stmt field
W_NUM = 1.5            # weight of the numeric-token field
MERGE = "cov"          # how populations are merged: raw | norm | cov (see merge())
CAND = 2               # per-field candidate pool = CAND * limit
PARTS_VERSION = "p2"
BLEND = float(os.environ.get("PRINCIPIA_PARTS_BLEND", "0.7") or 0)  # weight of the plain index's score in the final one

# which populations a source can hold (prunes tables when a source filter is given)
SOURCE_POPS = {"corpus": ("paper", "stmt"), "ccc": ("paper",), "oam": ("web",), "pa": ("web",), "stacks": ("stmt", "formal"),
               "aac": ("stmt", "formal"), "fc": ("formal", "stmt"), "sc": ("stmt",), "md": ("stmt",), "atlas": ("stmt",),
               "reservoir": ("formal",), "notes": ("note",), "work": ("file", "formal")}
KIND_POPS = {"work": ("paper", "web"), "statement": ("stmt",), "formal": ("formal",), "internal": ("note", "file", "formal")}


def take_flag(av):
    """Handle `--index v2|v1` in an argv list (lit, prior): set PRINCIPIA_INDEX, return argv without it."""
    av, out, i = list(av), [], 0
    while i < len(av):
        if av[i] == "--index" and i + 1 < len(av):
            os.environ["PRINCIPIA_INDEX"] = av[i + 1]
            i += 2
        elif av[i].startswith("--index="):
            os.environ["PRINCIPIA_INDEX"] = av[i].split("=", 1)[1]
            i += 1
        else:
            out.append(av[i])
            i += 1
    return out


def tab(pop, field):
    return f"pt_{pop}_{field}"


_ROUTE = []


def forced():
    """'v2', 'v1' or None: PRINCIPIA_INDEX (or --index) forces the scoring everywhere, prior included."""
    v = os.environ.get("PRINCIPIA_INDEX", "").lower()
    return "v2" if v in ("v2", "2", "parts") else "v1" if v in ("v1", "1", "plain", "off") else None


@contextlib.contextmanager
def route(name):
    """Scope in which search routes as `name` (see enabled)."""
    _ROUTE.append(name)
    try:
        yield
    finally:
        _ROUTE.pop()


def enabled():
    """Whether the partitioned scoring is on (it is still used only when the index holds the tables). Unset: automatic, on
    for everything except `prior`'s claim searches (route "prior"), which lose to the plain scoring (#297: .468 -> .437).
    PRINCIPIA_INDEX=v2 / v1 forces either, prior included."""
    f = forced()
    if f:
        return f == "v2"
    return "prior" not in _ROUTE


def schema(db):
    for p in POPS:
        for f in FIELDS:
            tok = "unicode61" if f == "num" else "porter unicode61"
            db.execute(f"CREATE VIRTUAL TABLE IF NOT EXISTS {tab(p, f)} USING fts5(x, tokenize='{tok}', content='', "
                       "contentless_delete=1)")
    db.execute("CREATE TABLE IF NOT EXISTS pt_rec(rowid INTEGER PRIMARY KEY, pop TEXT)")
    db.execute("CREATE TABLE IF NOT EXISTS pt_chunk(chunk INTEGER PRIMARY KEY, rec INT)")
    db.execute("CREATE INDEX IF NOT EXISTS pt_chunk_rec ON pt_chunk(rec)")
    db.execute("INSERT OR REPLACE INTO meta VALUES('parts',?)", (PARTS_VERSION,))


def build_wanted(db):
    """True when this builder should maintain the pt_* tables: asked for now (flag) or the index already has them."""
    if forced() == "v2":
        return True
    try:
        return bool(db.execute("SELECT 1 FROM meta WHERE k='parts'").fetchone())
    except sqlite3.Error:
        return False


def pop_of(rec):
    kind, src = rec["kind"], rec["source"]
    if src == "notes":
        return "note"
    if kind == "statement":
        return "stmt"
    if kind == "formal" or rec.get("subkind") == "lean-file":
        return "formal"
    if kind == "work":
        return "paper" if src in ("corpus", "ccc") else "web"
    return "file"


def _chunks(text):
    from principia import unified
    return [text[a:a + ln] for a, ln in unified.chunk_spans(text, CHUNK, OVERLAP)]


def add(db, rowid, rec, ftitle, ftext, fstmt, ftags, stmt_raw="", raw_text=""):
    """Index one record (fields already folded as for `fts`). stmt_raw: the paper's statements, unfolded and unlimited."""
    from principia import unified
    pop = pop_of(rec)
    db.execute("INSERT OR REPLACE INTO pt_rec VALUES(?,?)", (rowid, pop))

    def put(field, s):
        if s and s.strip():
            db.execute(f"INSERT INTO {tab(pop, field)}(rowid,x) VALUES(?,?)", (rowid, s))
    put("title", ftitle)
    put("tags", ftags)
    if pop == "note":
        for c in _chunks(ftext):
            cur = db.execute("INSERT INTO pt_chunk(rec) VALUES(?)", (rowid,))
            db.execute(f"INSERT INTO {tab(pop, 'text')}(rowid,x) VALUES(?,?)", (cur.lastrowid, c))
    else:
        put("text", ftext)
    put("stmt", unified.fold(stmt_raw[:STMT_MAX]) if stmt_raw else fstmt)
    nums = numtok.tokens(" ".join(x for x in (rec.get("title") or "", raw_text, stmt_raw[:STMT_MAX]) if x))
    put("num", " ".join(nums))


def delete_where(db, where, args):
    """Drop the pt_* rows of the records matching `where` (called before the records themselves are deleted)."""
    try:
        rows = [r[0] for r in db.execute(f"SELECT rowid FROM records WHERE {where}", args)]
        if not rows:
            return
        for i in range(0, len(rows), 500):
            part = rows[i:i + 500]
            qm = ",".join("?" * len(part))
            pops = {r[0] for r in db.execute(f"SELECT pop FROM pt_rec WHERE rowid IN ({qm})", part)}
            chunks = [r[0] for r in db.execute(f"SELECT chunk FROM pt_chunk WHERE rec IN ({qm})", part)]
            for p in pops:
                for f in FIELDS:
                    if f == "text" and p == "note":
                        for j in range(0, len(chunks), 500):
                            c = chunks[j:j + 500]
                            db.execute(f"DELETE FROM {tab(p, f)} WHERE rowid IN ({','.join('?' * len(c))})", c)
                    else:
                        db.execute(f"DELETE FROM {tab(p, f)} WHERE rowid IN ({qm})", part)
            db.execute(f"DELETE FROM pt_chunk WHERE rec IN ({qm})", part)
            db.execute(f"DELETE FROM pt_rec WHERE rowid IN ({qm})", part)
    except sqlite3.OperationalError:
        pass  # no pt_* tables


def optimize(db):
    for p in POPS:
        for f in FIELDS:
            db.execute(f"INSERT INTO {tab(p, f)}({tab(p, f)}) VALUES('optimize')")


# ------------------------------------------------------------------ search side
def active(ix):
    """True when the flag is set and this index has the tables."""
    if not enabled():
        return False
    v = ix.__dict__.get("_parts")
    if v is None:
        try:
            v = bool(ix.db.execute("SELECT 1 FROM meta WHERE k='parts'").fetchone())
        except sqlite3.Error:
            v = False
        ix._parts = v
    return v


def pops_for(ix, f):
    """Populations a filter set can reach (a pruning only: the SQL filters still apply)."""
    from principia import unified
    pops = set(POPS)
    srcs = unified._csv(f.get("source"))
    if srcs:
        pops &= {p for s in srcs for p in SOURCE_POPS.get(s, POPS)}
    kinds = unified._csv(f.get("kind"))
    if kinds:
        pops &= {p for k in kinds for p in KIND_POPS.get(k, POPS)}
    return [p for p in POPS if p in pops]


def _field_rows(ix, pop, field, expr, where, args, k):
    t = tab(pop, field)
    chunked = pop == "note" and field == "text"
    if chunked:  # best chunk per note; the chunk pool is cut before the filters, so it is wide when there are filters
        n = k * (30 if where else 6)
        sql = (f"SELECT c.rec, x.s FROM (SELECT rowid, -bm25({t}) AS s FROM {t} WHERE {t} MATCH ? ORDER BY bm25({t}) LIMIT ?) x "
               "JOIN pt_chunk c ON c.chunk=x.rowid JOIN records r ON r.rowid=c.rec "
               + ("WHERE " + " AND ".join(where) if where else "") + " ORDER BY x.s DESC")
        best = {}
        for rec, sc in ix.db.execute(sql, (expr, n, *args)):
            if rec not in best:
                best[rec] = sc
        return sorted(best.items(), key=lambda kv: -kv[1])[:k]
    else:
        sql = (f"SELECT {t}.rowid, -bm25({t}) AS s FROM {t} " + f"JOIN records r ON r.rowid={t}.rowid "
               + f"WHERE {t} MATCH ?" + "".join(" AND " + w for w in where) + f" ORDER BY bm25({t}) LIMIT ?")
    return ix.db.execute(sql, (expr, *args, k)).fetchall()


def rec_scores(ix, terms, f, limit, hq=False, num_terms=()):
    """{rowid: score} like Index.rec_scores, from the per-population field tables."""
    from principia import unified
    expr = unified.match_expr(terms)
    where, args = ix.filters_sql(f)
    if hq:
        where.append(unified.HQ_SQL)
    pops = ["paper"] if hq else pops_for(ix, f)
    w = {"title": unified.W_TITLE, "text": unified.W_TEXT, "stmt": unified.W_STMT, "tags": unified.W_TAGS, "num": W_NUM}
    k = max(int(limit) * CAND, 50)
    per_pop = {}
    for pop in pops:
        acc = {}
        for field in FIELDS:
            if field == "num":
                if not num_terms:
                    continue
                e = " OR ".join(f'"{t}"' for t in num_terms)
            else:
                e = expr
            for rowid, s in _field_rows(ix, pop, field, e, where, args, k):
                acc[rowid] = acc.get(rowid, 0.0) + w[field] * s
        if acc:
            per_pop[pop] = acc
    att = {p: attainable(ix, p, terms) for p in per_pop} if os.environ.get("PRINCIPIA_PARTS_MERGE", MERGE) == "cov" else None
    return merge(per_pop, limit, att)


POP_PRIOR = {"paper": 1.0, "web": 1.0, "stmt": 1.0, "formal": 1.0, "note": 1.0, "file": 1.0}


def attainable(ix, pop, terms):
    """What a record could score in this population for these terms, about: sum over terms of the term's idf in the
    population's title table times the title weight times (k1+1). The idf is FTS5's (floored at 0.1 so a term found in
    most records cannot zero the divisor)."""
    from principia import unified
    st = unified.stem_words(terms)
    cache = ix.__dict__.setdefault("_pdf", {})
    n = cache.get(("N", pop))
    if n is None:
        n = cache[("N", pop)] = max(ix.db.execute("SELECT count(*) FROM pt_rec WHERE pop=?", (pop,)).fetchone()[0], 1)
    v = f"temp.v_{pop}"
    if ("v", pop) not in cache:
        ix.db.execute(f"CREATE VIRTUAL TABLE IF NOT EXISTS {v} USING fts5vocab(main, {tab(pop, 'title')}, 'row')")
        cache[("v", pop)] = True
    tot = 0.0
    for t in terms:
        stem = st.get(t) or t
        if (pop, stem) not in cache:
            r = ix.db.execute(f"SELECT doc FROM {v} WHERE term=?", (stem,)).fetchone()
            cache[(pop, stem)] = r[0] if r else 0
        df = cache[(pop, stem)]
        # a term the population does not hold at all still belongs to the query: it is the rarest word there
        tot += max(math.log((n - df + 0.5) / (df + 0.5)) if n > df else 0.0, 0.1)
    return max(tot * unified.W_TITLE * 2.2, 1.0)


def merge(per_pop, limit, att=None):
    """raw: scores of the populations side by side. norm: each population's scores divided by its best, times the best of
    all populations, times the population's prior (POP_PRIOR)."""
    mode = os.environ.get("PRINCIPIA_PARTS_MERGE", MERGE)
    out = {}
    if mode == "cov" and per_pop and att:
        g = max(max(a.values()) for a in per_pop.values())
        gm = max(att.values())
        for p, a in per_pop.items():
            for r, s in a.items():
                out[r] = s / att[p] * g * POP_PRIOR.get(p, 1.0)
    elif mode != "raw" and per_pop:
        tops = {p: max(a.values()) for p, a in per_pop.items()}
        g = max(tops.values())
        for p, a in per_pop.items():
            for r, s in a.items():
                out[r] = s * g / tops[p] * POP_PRIOR.get(p, 1.0)
    else:
        for a in per_pop.values():
            out.update(a)
    if len(out) > limit:
        out = dict(sorted(out.items(), key=lambda kv: -kv[1])[:int(limit)])
    return out


def note_rows(ix, expr, f, limit, weights):
    """Index.note_rows from the note population: title + chunked text, each with its own statistics (same row shape)."""
    where, args = ix.filters_sql(f)
    acc = {}
    for field, w in zip(("title", "text", "stmt", "tags"), weights):
        if w:
            for rowid, s in _field_rows(ix, "note", field, expr, where, args, max(int(limit) * CAND, 50)):
                acc[rowid] = acc.get(rowid, 0.0) + w * s
    top = sorted(acc.items(), key=lambda kv: -kv[1])[:int(limit)]
    out = []
    for rowid, s in top:
        r = ix.db.execute("SELECT r.id, json_extract(r.authors,'$[0]'), json_extract(r.extra,'$.dt'), r.title, "
                          "json_extract(r.extra,'$.channel'), json_extract(r.extra,'$.page'), json_extract(r.extra,'$.consts') "
                          "FROM records r WHERE r.rowid=?", (rowid,)).fetchone()
        out.append((*r, s))
    return out


def num_hits(ix, text, f=None, limit=30, pops=("paper", "web", "stmt")):
    """Records whose numeric tokens (numtok) meet those of `text`: [(record row, score, [shared stored tokens])], best first.
    The numeric channel of ./p prior: a constant written another way (21/25 for 0.84) still matches."""
    toks = numtok.tokens(text, cap=120)
    if not toks:
        return []
    where, args = ix.filters_sql(dict(f or {}))
    e = " OR ".join(f'"{t}"' for t in toks)
    acc = {}
    for pop in pops:
        for rowid, s in _field_rows(ix, pop, "num", e, where, args, limit * 3):
            acc[rowid] = max(acc.get(rowid, 0.0), s)
    out = []
    for rowid, s in sorted(acc.items(), key=lambda kv: -kv[1])[:limit]:
        r = ix.db.execute("SELECT * FROM records WHERE rowid=?", (rowid,)).fetchone()
        out.append((r, s, sorted(set(numtok.tokens((r["title"] or "") + " " + (r["text"] or ""))) & set(toks))[:3]))
    return out


def blend(new, old, a):
    """(1-a) * partitioned score + a * plain score over the union of the candidates (the plain index is the safety net)."""
    return {r: (1 - a) * new.get(r, 0.0) + a * old.get(r, 0.0) for r in set(new) | set(old)}


def num_scores(ix, num_terms, f, limit, hq=False):
    """{rowid: W_NUM * bm25} of the numeric-token field alone (best population per record)."""
    if not num_terms:
        return {}
    from principia import unified
    where, args = ix.filters_sql(f)
    if hq:
        where.append(unified.HQ_SQL)
    e = " OR ".join(f'"{t}"' for t in num_terms)
    out = {}
    for pop in (["paper"] if hq else pops_for(ix, f)):
        for rowid, s in _field_rows(ix, pop, "num", e, where, args, max(int(limit), 50)):
            out[rowid] = W_NUM * s
    return out
