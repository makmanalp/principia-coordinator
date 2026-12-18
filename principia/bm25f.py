"""BM25F and its relatives, scored exactly in SQL over every FTS5 match (#302). Optional: the default ranking is unchanged.

FTS5's bm25() weights columns before saturation but normalises by the length of the whole row; real BM25F (Robertson,
Zaragoza & Taylor 2004) normalises each field by its own length and combines the fields before one saturation:

    x_t = sum_f w_f * tf(t,f) / (1 - b_f + b_f * len_f / avglen_f)        score = sum_t idf_t * (k1+1) x_t / (k1 + x_t)

Nothing is stored per term: term frequencies come from `fts5vocab(fts, 'instance')` (the FTS5 index itself, positions are
kept since detail=full), document frequencies from `fts_voc`. The only additions to an index are two small tables, built
from FTS5's own %_docsize rows by `build(db)` (a few MB), plus meta('bm25f'):

    bf_len(t, doc, c, n)       length in tokens of field c (a column name; '' = the whole row) of row doc of FTS table t
    bf_stat(t, pop, c, ndocs, nonempty, tot)   per-field totals, whole index (pop '*') and per population (pop from pt_rec)

Switch (one build serves a sweep): PRINCIPIA_BM25F="variant=bm25f,k1=1.2,b=0.75,delta=1,group=none,..." (empty/unset: off).
  variant  bm25  FTS5's formula, rebuilt in SQL (a check of this module: equals bm25(fts, weights))
           bm25f one saturation over the length-normalised weighted tf (default of the switch)
           bm25plus  bm25f + delta for every matched term (Lv & Zhai 2011)
           bm25l     bm25f with the tf shifted by delta (Lv & Zhai 2011)
           tfidf     weighted tf, no length normalisation: idf * (1 + ln x)
  k1, b (all fields) or bt/bx/bs/bg (title/text/statements/tags), wt/wx/ws/wg weights, delta, scale (output factor),
  group  none (index-wide idf and field lengths) | pop (per population of pt_rec: paper, stmt, formal, note, ...)
  avg    all (mean over every row, FTS5's convention) | nonempty (mean over rows holding the field)
Without bf_len / bf_stat the switch is ignored (FTS5's bm25 is used), so an old index keeps working.
"""
import math
import re
import sqlite3
from principia import flags

FIELDS = ("title", "text", "statements", "tags")   # the columns of fts, in order
KEYS = ("t", "x", "s", "g")                         # their parameter suffixes: bt, wt, ...
VARIANTS = ("bm25", "bm25f", "bm25plus", "bm25l", "tfidf")
DEFAULT_W = (3.0, 1.0, 1.5, 0.5)
DEFAULT_B = (0.5, 0.75, 0.75, 0.5)
IDF_FLOOR = 1e-6   # FTS5's: a term in more than half of the rows scores about 0


def varints(blob):
    """SQLite varints (big-endian 7-bit groups, high bit = more) as FTS5 stores them in %_docsize."""
    out, n = [], 0
    for byte in blob:
        n = (n << 7) | (byte & 0x7F)
        if not byte & 0x80:
            out.append(n)
            n = 0
    return out


# ------------------------------------------------------------------ build side
def build(db, log=None):
    """(Re)build bf_len / bf_stat for fts from its %_docsize table. Cheap (seconds); call after the FTS rows changed."""
    db.execute("CREATE TABLE IF NOT EXISTS bf_len(t TEXT, doc INT, c TEXT, n INT, PRIMARY KEY(t, doc, c)) WITHOUT ROWID")
    db.execute("CREATE TABLE IF NOT EXISTS bf_stat(t TEXT, pop TEXT, c TEXT, ndocs INT, nonempty INT, tot INT, "
               "PRIMARY KEY(t, pop, c)) WITHOUT ROWID")
    db.execute("DELETE FROM bf_len WHERE t='fts'")
    db.execute("DELETE FROM bf_stat WHERE t='fts'")
    rows = []
    for doc, blob in db.execute("SELECT id, sz FROM fts_docsize"):
        ns = varints(blob)
        for c, n in zip(FIELDS, ns):
            if n:
                rows.append(("fts", doc, c, n))
        rows.append(("fts", doc, "", sum(ns)))
        if len(rows) > 50000:
            db.executemany("INSERT INTO bf_len VALUES(?,?,?,?)", rows)
            rows = []
    db.executemany("INSERT INTO bf_len VALUES(?,?,?,?)", rows)
    ndocs = db.execute("SELECT count(*) FROM fts_docsize").fetchone()[0]
    for c in FIELDS + ("",):
        ne, tot = db.execute("SELECT count(*), COALESCE(sum(n),0) FROM bf_len WHERE t='fts' AND c=?", (c,)).fetchone()
        db.execute("INSERT INTO bf_stat VALUES('fts','*',?,?,?,?)", (c, ndocs, ne, tot))
    if _has(db, "pt_rec"):
        for c in FIELDS + ("",):
            for pop, nd, ne, tot in db.execute(
                    "SELECT p.pop, (SELECT count(*) FROM pt_rec q WHERE q.pop=p.pop), count(*), COALESCE(sum(l.n),0) "
                    "FROM pt_rec p JOIN bf_len l ON l.t='fts' AND l.doc=p.rowid AND l.c=? GROUP BY p.pop", (c,)).fetchall():
                db.execute("INSERT INTO bf_stat VALUES('fts',?,?,?,?,?)", (pop, c, nd, ne, tot))
    db.execute("INSERT OR REPLACE INTO meta VALUES('bm25f','b1')")
    if log:
        log(f"bm25f: {len(rows)} length rows (last batch), {ndocs} fts rows")


def _has(db, name):
    try:
        return bool(db.execute("SELECT 1 FROM sqlite_master WHERE name=?", (name,)).fetchone())
    except sqlite3.Error:
        return False


# ------------------------------------------------------------------ switch
def config(env=None):
    """None when off, else the parameter dict of PRINCIPIA_BM25F."""
    s = (flags.get("PRINCIPIA_BM25F") if env is None else env).strip()
    if not s or s.lower() in ("0", "off", "fts5"):
        return None
    c = dict(variant="bm25f", k1=1.2, delta=None, scale=1.0, group="none", avg="all", brow=0.75)
    c["w"], c["b"] = list(DEFAULT_W), list(DEFAULT_B)
    for kv in s.split(","):
        k, _, v = kv.partition("=")
        k, v = k.strip(), v.strip()
        if not k:
            continue
        if not v and k in VARIANTS:
            k, v = "variant", k
        if k in ("variant", "group", "avg"):
            c[k] = v
        elif k == "b":
            c["b"] = [float(v)] * 4
        elif k in ("k1", "delta", "scale", "brow"):
            c[k] = float(v)
        elif len(k) == 2 and k[0] in "bw" and k[1] in KEYS:
            c[k[0]][KEYS.index(k[1])] = float(v)
    if c["variant"] not in VARIANTS:
        raise ValueError(f"PRINCIPIA_BM25F: variant {c['variant']!r} not in {VARIANTS}")
    if c["delta"] is None:
        c["delta"] = {"bm25plus": 1.0, "bm25l": 0.5}.get(c["variant"], 0.0)
    return c


def available(db):
    """True when the index holds the length tables (a stale one is fine: a missing length falls back to the average)."""
    try:
        return bool(db.execute("SELECT 1 FROM meta WHERE k='bm25f'").fetchone())
    except sqlite3.Error:
        return False


# ------------------------------------------------------------------ search side
def _tokens(terms):
    """(stems, multi): the porter stems of every part of every query term; multi = the AND expression of the terms
    the tokenizer splits (erdos_1), which FTS5 matches as a conjunction, or ''."""
    from principia import unified
    parts, ands = [], []
    for t in terms:
        ps = re.findall(r"[^\W_]+", t)
        parts += ps
        if len(ps) > 1:
            ands.append(unified._term(t))
    st = unified.stem_words(parts)
    return list(dict.fromkeys(st.get(p) or p for p in parts)), " OR ".join(unified._term(t) for t in terms) if ands else ""


_TF = {}


def _idf(n, df):
    if df <= 0 or n <= 0:
        return 0.0
    v = math.log((n - df + 0.5) / (df + 0.5))
    return v if v > 0 else IDF_FLOOR


def scores(db, terms, where, args, limit, cfg, hq_sql=None):
    """{fts rowid: score} of the best `limit` rows (all matches are scored) under the filters `where`/`args` (Index.filters_sql)."""
    stems, multi = _tokens(terms)
    if not stems:
        return {}
    variant, k1, delta = cfg["variant"], cfg["k1"], cfg["delta"]
    by_pop = cfg["group"] == "pop" and _has(db, "pt_rec")
    ph = ",".join("?" * len(stems))
    vi = _vocab(db, "bf_inst", "fts", "instance")
    # 1. every (row, term, field) frequency, unfiltered (per-population df needs all of them)
    key = tuple(stems)
    if _TF.get(id(db)) != key or not db.execute("SELECT 1 FROM temp.sqlite_master WHERE name='bf_tf'").fetchone():  # the same terms again (the high-quality pool of one search): reuse the table
        db.execute("DROP TABLE IF EXISTS temp.bf_tf")
        db.execute(f"CREATE TEMP TABLE bf_tf AS SELECT doc, term, col, count(*) AS n FROM {vi} WHERE term IN ({ph}) "
                   "GROUP BY term, doc, col", stems)
        _TF.clear()
        _TF[id(db)] = key
    # 2. statistics: (pop, field) -> weight, b, avg length ; (pop, term) -> idf
    stat = {}
    for pop, c, nd, ne, tot in db.execute("SELECT pop, c, ndocs, nonempty, tot FROM bf_stat WHERE t='fts'"):
        stat[(pop, c)] = (nd, ne, tot)
    pops = sorted({p for p, _ in stat if p != "*"}) if by_pop else ["*"]
    prm, idfs = [], []
    for pop in pops:
        nd = stat.get((pop, ""), (0, 0, 0))[0]
        for i, c in enumerate(FIELDS):
            _, ne, tot = stat.get((pop, c), (0, 0, 0))
            avg = tot / (nd if cfg["avg"] == "all" else max(ne, 1)) if nd else 1.0
            prm.append((pop, c, cfg["w"][i], 0.0 if variant in ("bm25", "tfidf") else cfg["b"][i], max(avg, 1e-6)))
        nr, ne, tot = stat.get((pop, ""), (0, 0, 0))
        prm.append((pop, "", 0.0, 0.0, max(tot / nr, 1e-6) if nr else 1.0))  # whole-row average (variant bm25)
        if by_pop:
            dfs = dict(db.execute("SELECT t.term, count(DISTINCT t.doc) FROM temp.bf_tf t JOIN pt_rec g ON g.rowid=t.doc "
                                  "WHERE g.pop=? GROUP BY t.term", (pop,)).fetchall())
        else:
            v = _vocab(db, "bf_row", "fts", "row")
            dfs = {t: (db.execute(f"SELECT doc FROM {v} WHERE term=?", (t,)).fetchone() or (0,))[0] for t in stems}
        idfs += [(pop, t, _idf(nd, dfs.get(t, 0))) for t in stems]
    # 3. one statement: combine fields per (row, term), saturate, sum over terms
    pj = "JOIN pt_rec g ON g.rowid=tf.doc" if by_pop else ""
    pe = "g.pop" if by_pop else "'*'"
    if variant == "bm25":
        sat = "(? + 1.0) * a.x / (a.x + ? * (1.0 - ? + ? * COALESCE(R.n, rp.avg) / rp.avg))"
        sargs = [k1, k1, cfg["brow"], cfg["brow"]]  # FTS5 normalises the whole row, b = 0.75
    elif variant == "tfidf":
        sat, sargs = "(1.0 + ln(a.x))", []
    elif variant == "bm25l":
        sat, sargs = "(? + 1.0) * (a.x + ?) / (? + a.x + ?)", [k1, delta, k1, delta]
    elif variant == "bm25plus":
        sat, sargs = "(? + 1.0) * a.x / (? + a.x) + ?", [k1, k1, delta]
    else:
        sat, sargs = "(? + 1.0) * a.x / (? + a.x)", [k1, k1]
    rj = (f"LEFT JOIN bf_len R ON R.t='fts' AND R.doc=a.doc AND R.c='' JOIN p rp ON rp.pop=a.pop AND rp.c=''"
          if variant == "bm25" else "")
    sql = (
        "WITH p(pop,c,w,b,avg) AS (VALUES " + ",".join("(?,?,?,?,?)" for _ in prm) + "), "
        "ti(pop,term,idf) AS (VALUES " + ",".join("(?,?,?)" for _ in idfs) + ") "
        f"SELECT a.doc, SUM(ti.idf * ({sat})) * ? AS s FROM ("
        f"SELECT tf.doc AS doc, tf.term AS term, {pe} AS pop, "
        "SUM(p.w * tf.n / (1.0 - p.b + p.b * COALESCE(L.n, p.avg) / p.avg)) AS x "
        f"FROM temp.bf_tf tf JOIN records r ON r.rowid=tf.doc {pj} "
        f"JOIN p ON p.pop={pe} AND p.c=tf.col LEFT JOIN bf_len L ON L.t='fts' AND L.doc=tf.doc AND L.c=tf.col "
        "WHERE 1" + "".join(" AND " + w for w in where) + (f" AND {hq_sql}" if hq_sql else "") +
        " GROUP BY tf.doc, tf.term) a JOIN ti ON ti.pop=a.pop AND ti.term=a.term " + rj +
        (" WHERE a.doc IN (SELECT rowid FROM fts WHERE fts MATCH ?)" if multi else "") +
        " GROUP BY a.doc ORDER BY s DESC LIMIT ?")
    # placeholders in text order: p values, ti values, the select list (saturation, scale), the filters, MATCH, limit
    qargs = [v for row in prm for v in row] + [v for row in idfs for v in row] + sargs + [cfg["scale"]] + list(args)
    if multi:
        qargs.append(multi)
    qargs.append(int(limit))
    return {r[0]: r[1] for r in db.execute(sql, qargs)}


def _vocab(db, name, table, kind):
    v = f"temp.{name}"
    if not db.execute("SELECT 1 FROM temp.sqlite_master WHERE name=?", (name,)).fetchone():
        db.execute(f"CREATE VIRTUAL TABLE temp.{name} USING fts5vocab(main, {table}, '{kind}')")
    return v
