"""card_lane: claim sentences searched in the result cards (work/result-cards/cards.jsonl, one paraphrased sentence per theorem).

Why (backlog #354): a paper with no abstract and no extracted statements (Terras 1976, Steiner 1978: scans, title-only
records) is searchable by its title alone, so `prior` never returned it for the claims it is the classic source of. The
cards carry each result's one-sentence claim, objects and Rosetta terms, so they stand in for the missing text. Full weight for papers whose record has no abstract and no statements; for papers the other lanes read, only a strong
match counts, at half weight (generic Collatz words in a short card otherwise outrank them: 'every orbit' hit a
Banach-density card at 9.7). Query-time
only (no index build): a small in-memory FTS5 table over the cards, bm25 over claim (1.0) and objects/terms/result id (0.5).
"""
import atexit
import re
import sqlite3

from principia import cards, corpus, flags

MIN_BM = 8.0   # raw bm25 a card needs (about one distinctive shared phrase); below it a card is noise
W_CARD = 0.6   # weight per bm25 point, up to CARD_CAP points (a unified statement hit is 0.4 per point up to 12-20)
CARD_CAP = 16.0
COVERED_MIN, COVERED = 14.0, 0.5  # a paper with an abstract or statements: only a strong card match (bm25 >= 14) counts, at half weight
_CACHE = {}
# Rosetta (docs/ROSETTA.md): "stopping time" is the outside name of "some iterate drops below n" (Terras 1976); a claim in the
# plain words must meet a card in the classic ones
_STOPPING = re.compile(r"\b(?:drops?|falls?|dips?|goes|descends?|reaches?|attains?)\s+below\b|\biterates?\b.{0,40}\bbelow\b", re.I)


# Query-side synonym groups for the plain words of a claim against the classic words of a card (PRINCIPIA_PRIOR_ROSETTA=cards):
# "rises in one block and then falls" is Steiner's "one run of ascending steps followed by one run of descending steps".
SYNONYMS = (("rise", "rises", "rising", "ascend", "ascending", "increase", "increasing"),
            ("fall", "falls", "falling", "descend", "descending", "decrease", "decreasing"),
            ("block", "blocks", "run", "runs", "segment", "stretch"))


def expand(toks):
    """toks plus the other members of every synonym group a token belongs to (order kept, no repeats), when the claim uses
    at least two of the groups (a rise-and-fall claim); one group alone is common words ('run', 'block') and its expansion put a
    stray card on top of prior:0bb9816b65."""
    hit = [g for g in SYNONYMS if any(t in g for t in toks)]
    if len(hit) < 2:
        return list(toks)
    out = list(toks)
    for g in hit:
        out += [w for w in g if w not in out]
    return out


def reset():
    """Close the cached in-memory index and forget it."""
    if _CACHE.get("db") is not None:
        _CACHE["db"].close()
    _CACHE.clear()


atexit.register(reset)


def _db():
    cs = cards.load()
    key = id(cs)
    if _CACHE.get("key") != key:
        reset()  # close the replaced index now, not at GC
        db = sqlite3.connect(":memory:")
        db.execute("CREATE VIRTUAL TABLE f USING fts5(claim, aux, tokenize='porter unicode61')")
        for i, c in enumerate(cs):
            aux = " ".join(list(c.get("objects") or []) + list(c.get("rosetta_terms") or []) + [c.get("result_id") or ""])
            db.execute("INSERT INTO f(rowid,claim,aux) VALUES(?,?,?)", (i, c.get("claim") or "", aux))
        _CACHE.update(key=key, db=db, cards=cs)
    return _CACHE["db"], _CACHE["cards"]


GARBLE_MIN_DF = 10     # a word of 3+ letters in fewer than this many index records is not a word (OCR junk)
GARBLE_MAX = 0.42      # share of such words in a paper's statements above which the extraction is garbled: Terras .44, Lagarias 1990 .44,
                       # Everett .57 against Sander .27, Kontorovich-Sinai .32, Eliahou .38, Leavens-Vermeulen .35, Buttsworth .35
_GARBLE = {}


def garbled(rec, df):
    """Are the paper's extracted statements mostly OCR junk? `df(word)` is the word's document frequency in the unified index
    (Index.term_df). Memoised per paper key (the index changes only with a rebuild, which is a new process)."""
    key = rec.get("key")
    if key not in _GARBLE:
        words = re.findall(r"[A-Za-z]{3,}", " ".join(s.get("text") or "" for s in rec.get("statements") or []).lower())
        _GARBLE[key] = bool(words) and sum(df(w) < GARBLE_MIN_DF for w in words) / len(words) > GARBLE_MAX
    return _GARBLE[key]


def covered(rec, card, df=None):
    """Do the paper's own abstract and statements read it well enough that a card only supplements them? An abstract does.
    Statements do unless they are garbled (see garbled; without `df` they always do). Terras 1976 got 11 statements from the
    extractor on 19 Dec (f286281c), full of "encoding vectors" and broken formulas; counting them as coverage took his card
    out of the full-weight lane and cost five prior rows. Sander 1990 and Kontorovich-Sinai 2002, fair scans with readable
    statements, stay covered: a full-weight card on top pushed them over Krasikov-Lagarias and Kurtz."""
    if rec.get("abstract"):
        return True
    if not rec.get("statements"):
        return False
    return not (df is not None and garbled(rec, df))


def search(claim, n=5):
    """[(card, weight, bm25)] best cards for one claim sentence (at most n, bm25 >= MIN_BM)."""
    toks = [t for t in dict.fromkeys(corpus.tokens(claim)) if re.fullmatch(r"[a-z0-9]+", t)]
    if len(toks) < 3:
        return []
    if _STOPPING.search(claim or ""):
        toks += ["stopping", "time"]
    if flags.get("PRINCIPIA_PRIOR_ROSETTA") in ("cards", "both"):
        toks = expand(toks)
    db, cs = _db()
    q = " OR ".join(f'"{t}"' for t in toks)
    try:
        rows = db.execute("SELECT rowid, -bm25(f,1.0,0.5) FROM f WHERE f MATCH ? ORDER BY 2 DESC LIMIT ?", (q, n)).fetchall()
    except sqlite3.Error:
        return []
    return [(cs[i], W_CARD * min(s, CARD_CAP), s) for i, s in rows if s >= MIN_BM]
