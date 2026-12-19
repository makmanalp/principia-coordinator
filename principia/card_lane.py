"""card_lane: claim sentences searched in the result cards (work/result-cards/cards.jsonl, one paraphrased sentence per theorem).

Why (backlog #354): a paper with no abstract and no extracted statements (Terras 1976, Steiner 1978: scans, title-only
records) is searchable by its title alone, so `prior` never returned it for the claims it is the classic source of. The
cards carry each result's one-sentence claim, objects and Rosetta terms, so they stand in for the missing text. Full weight for papers whose record has no abstract and no statements; for papers the other lanes read, only a strong
match counts, at half weight (generic Collatz words in a short card otherwise outrank them: 'every orbit' hit a
Banach-density card at 9.7). Query-time
only (no index build): a small in-memory FTS5 table over the cards, bm25 over claim (1.0) and objects/terms/result id (0.5).
"""
import re
import sqlite3

from principia import cards, corpus

MIN_BM = 8.0   # raw bm25 a card needs (about one distinctive shared phrase); below it a card is noise
W_CARD = 0.6   # weight per bm25 point, up to CARD_CAP points (a unified statement hit is 0.4 per point up to 12-20)
CARD_CAP = 16.0
COVERED_MIN, COVERED = 14.0, 0.5  # a paper with an abstract or statements: only a strong card match (bm25 >= 14) counts, at half weight
_CACHE = {}
# Rosetta (docs/ROSETTA.md): "stopping time" is the outside name of "some iterate drops below n" (Terras 1976); a claim in the
# plain words must meet a card in the classic ones
_STOPPING = re.compile(r"\b(?:drops?|falls?|dips?|goes|descends?|reaches?|attains?)\s+below\b|\biterates?\b.{0,40}\bbelow\b", re.I)


def _db():
    cs = cards.load()
    key = id(cs)
    if _CACHE.get("key") != key:
        db = sqlite3.connect(":memory:")
        db.execute("CREATE VIRTUAL TABLE f USING fts5(claim, aux, tokenize='porter unicode61')")
        for i, c in enumerate(cs):
            aux = " ".join(list(c.get("objects") or []) + list(c.get("rosetta_terms") or []) + [c.get("result_id") or ""])
            db.execute("INSERT INTO f(rowid,claim,aux) VALUES(?,?,?)", (i, c.get("claim") or "", aux))
        _CACHE.clear()
        _CACHE.update(key=key, db=db, cards=cs)
    return _CACHE["db"], _CACHE["cards"]


def search(claim, n=5):
    """[(card, weight, bm25)] best cards for one claim sentence (at most n, bm25 >= MIN_BM)."""
    toks = [t for t in dict.fromkeys(corpus.tokens(claim)) if re.fullmatch(r"[a-z0-9]+", t)]
    if len(toks) < 3:
        return []
    if _STOPPING.search(claim or ""):
        toks += ["stopping", "time"]
    db, cs = _db()
    q = " OR ".join(f'"{t}"' for t in toks)
    try:
        rows = db.execute("SELECT rowid, -bm25(f,1.0,0.5) FROM f WHERE f MATCH ? ORDER BY 2 DESC LIMIT ?", (q, n)).fetchall()
    except sqlite3.Error:
        return []
    return [(cs[i], W_CARD * min(s, CARD_CAP), s) for i, s in rows if s >= MIN_BM]
