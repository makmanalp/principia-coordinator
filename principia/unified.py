"""unified: one local typed index over every local source (#276; schema in work/lit-design/RECORDS.md).

  ./p lit index [--build] [--rebuild] [--only a,b] [--stats] [--json]     build / refresh / describe it

DB: $PRINCIPIA_UNIFIED_DB, else unified.sqlite next to the corpus index (main checkout's work/corpus in a worktree, so a
test index never sees the real one). Local only, never pushed (paper text, GFDL statements, note bodies).

Records come from every local Source.records() (corpus, stacks, aac, fc, oam, sc, md, ccc, pa, reservoir), from library
folders no source stands for (principia/libindex.py) plus two
internal sources: `notes` (the fetched Principia notes pages, log/notes_cache) and `work` (our memos and fetched Lean under
work/, minus work/data, work/library, work/kg/raw). Paper bodies (work/library/<key>/text.txt + summary.md) and long
memos are cut into ~1500-char chunks in a second FTS table; chunk text is not stored (the table is contentless): a
snippet is read back from the file by offset.

Tables: records (core fields + ids + signals + quality + parent/grp), links (src, rel, dst), idmap (scheme, value, rid),
fts (title / text / statements / tags; contentless, porter), body (chunks; contentless) + chunks (offsets), files
(body file signatures), srcsig (per-source digest: a source whose records did not change is skipped), meta.

Text goes through textfold.fts_text at index AND query time (accents, dashes, Collatz-map spellings -> 3xp1).
Nothing is dropped at ingestion: off-topic senses (Collatz-Wielandt) become a signal and a red flag.
Dedupe: records of kind work sharing a strong id (doi, arxiv, zenodo, openalex W, isbn) get one `grp`; papers with no
strong id in common but the same normalised title, overlapping authors and years within 2 (weak_twin) join a group flagged weak (grp_weak=1).

Ranking (Index.search): bm25 over fts (title 3, text 1, statements 1.5, tags 0.5) + a saturating body term
W_BODY*b/(1+b/BODY_CAP) + phrase bonus, times the quality weight 1 + QW*(quality-0.5). quality() is documented below.
"""
import atexit
import bisect
import hashlib
import json
import math
import os
import re
import sqlite3
import sys
import time
from pathlib import Path

from principia import flags, hexagon, id_aliases, idents, lean_attached, ledgersearch, parsememo, paths, rosetta, textfold, zenodo_lean
from principia.litkit import snapshot_db
from principia.credibility import title_notice

SCHEMA_VERSION = "3"  # 3: records.cid (the record's own CURIE) and the xref table (#291); 2: body table detail=full (detail=column made bm25(body) 0 for every row, #296)
SIGNALS_VERSION = "s7"   # part of every source's srcsig: bump when signals()/quality()/record text change, so a build re-ingests (tests/test_signals_version.py enforces it, #613)
W_TITLE, W_TEXT, W_STMT, W_TAGS = 3.0, 1.0, 1.5, 0.5
W_BODY, BODY_CAP = 0.1, 8.0  # W_BODY was 0.5 while body bm25 was always 0 (#296); 0.1: neutral on eval v2, 0.5 hurt prior
QW = 0.6
RRF_K = 10.0  # rank-fusion constant for lit all: 1/(K+rank); small K keeps the top of each list apart from its tail
RRF_REL = 1.0  # relevance gate of the fusion: a hit's weight is times (its fitted score / the best score of the query) ** RRF_REL; 0 = plain RRF
RRF_QW = None  # trust weight of a live hit in the fusion (None: QW, the local index's); 1 + RRF_QW * (trust - 0.5)
TEXT_MAX = 8000          # characters of a record's text indexed in fts (the rest of a memo goes to body chunks)
STMT_FTS_MAX = 0         # characters of a paper's statements put in the paper's own fts row (each statement is also its own record). A long list
                         # lengthens the row and bm25's length normalisation sinks the paper below title-only matches (Lagarias 1985, 17 statements)
STORE_MAX = 1200         # characters of it stored in records (snippets); the index is contentless
CHUNK, OVERLAP = 1500, 200
BODY_MAX = 400_000       # characters of one body file chunked (very long memos and dumps are cut)
MAXTERMS, BODYTERMS = 16, 6
# A term in more than DF_MAX of all records adds almost no ranking signal but forces bm25 over most of the index (an OR of
# "if", "two", "1" matched 75% of 121k records: 0.33 s a query, 0.03 s without). Such terms are left out of the MATCH, but
# the DF_KEEP rarest terms always stay. Measured (docs/PRIOR-SWEEP.md): 0.30 is 1.31 -> 1.09 s per note with every eval row
# unchanged; a 10% cut lost rows. (An env var until #351; see flags.RETIRED.)
DF_MAX = 0.30
DF_KEEP = 4


def _tune():
    """PRINCIPIA_UNIFIED_TUNE="QW=0.8,BODY_CAP=4": override ranking constants (for tools/lit_eval.py tuning runs only)."""
    for kv in flags.get("PRINCIPIA_UNIFIED_TUNE").split(","):
        k, _, v = kv.partition("=")
        if k.strip() in ("QW", "BODY_CAP", "W_BODY", "W_TITLE", "W_TEXT", "W_STMT", "W_TAGS", "FLAG_PENALTY", "CLAIM_W", "STATUS_K", "LEAN_INTENT", "HQ_K", "PRIOR_QW", "PR_SHARE", "DEC_BONUS", "STMT_FTS_MAX", "TEMPLATE_W", "PA_CAP", "PA_TOP", "LOWTRUST_NEAR", "COORD", "RRF_K", "RRF_QW", "RRF_REL", "FRINGE_W", "CHILD_W") and v:
            globals()[k.strip()] = int(v) if k.strip() in ("STMT_FTS_MAX", "PA_CAP", "PA_TOP") else float(v)
LOCAL_SOURCES = ("corpus", "stacks", "aac", "fc", "oam", "fm", "sc", "md", "atlas", "ccc", "pa", "reservoir", "rst", "erd", "oeis", "github", "parts", "missing", "fringe", "library")
STUB_SOURCES = ("parts", "missing")  # metadata-only graph nodes: in no search table, hidden from results unless asked for
INTERNAL = ("notes", "work")
WORK_SKIP = ("data", "library", "kg/raw", "corpus/__pycache__")
WORK_EXT = (".md", ".tex", ".lean")
STOP = set("a an and are as at be by for from has have in is it its of on or that the this to was we with which "
           "via use using about between into over under not but all any can".split())

SCHEMA = """
CREATE TABLE IF NOT EXISTS records(rowid INTEGER PRIMARY KEY, id TEXT UNIQUE, source TEXT, kind TEXT, subkind TEXT,
  trust TEXT, status TEXT, title TEXT, text TEXT, url TEXT, date TEXT, year INT, authors TEXT, tags TEXT, ids TEXT,
  signals TEXT, quality REAL, local_only INT, extra TEXT, parent TEXT, grp TEXT, grp_weak INT DEFAULT 0, has_body INT DEFAULT 0,
  cid TEXT);
CREATE INDEX IF NOT EXISTS rec_src ON records(source);
CREATE INDEX IF NOT EXISTS rec_cid ON records(cid);
CREATE INDEX IF NOT EXISTS rec_grp ON records(grp);
CREATE INDEX IF NOT EXISTS rec_parent ON records(parent);
CREATE TABLE IF NOT EXISTS links(src TEXT, rel TEXT, dst TEXT);
CREATE INDEX IF NOT EXISTS links_src ON links(src);
CREATE INDEX IF NOT EXISTS links_dst ON links(dst);
CREATE TABLE IF NOT EXISTS idmap(scheme TEXT, value TEXT, rid TEXT);
CREATE INDEX IF NOT EXISTS idmap_sv ON idmap(scheme, value);
CREATE INDEX IF NOT EXISTS idmap_rid ON idmap(rid);
CREATE TABLE IF NOT EXISTS xref(cid TEXT NOT NULL, rid TEXT NOT NULL, origin TEXT, PRIMARY KEY(cid, rid));
CREATE INDEX IF NOT EXISTS xref_rid ON xref(rid);
CREATE VIRTUAL TABLE IF NOT EXISTS fts USING fts5(title, text, statements, tags, tokenize='porter unicode61',
  content='', contentless_delete=1);
CREATE VIRTUAL TABLE IF NOT EXISTS cfts USING fts5(title, text, statements, tags, tokenize='porter unicode61',
  content='', contentless_delete=1);
CREATE VIRTUAL TABLE IF NOT EXISTS body USING fts5(text, tokenize='porter unicode61', content='', contentless_delete=1);
CREATE TABLE IF NOT EXISTS chunks(rowid INTEGER PRIMARY KEY, rid TEXT, path TEXT, start INT, len INT);
CREATE INDEX IF NOT EXISTS chunks_rid ON chunks(rid);
CREATE INDEX IF NOT EXISTS chunks_path ON chunks(path);
CREATE TABLE IF NOT EXISTS files(path TEXT PRIMARY KEY, mtime_ns INT, size INT, rid TEXT);
CREATE TABLE IF NOT EXISTS srcsig(source TEXT PRIMARY KEY, sig TEXT, n INT, built TEXT, seconds REAL);
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS notepages(page TEXT PRIMARY KEY, size INT, mtime_ns INT);
CREATE TABLE IF NOT EXISTS notepage_ids(rid TEXT PRIMARY KEY, page TEXT);
CREATE INDEX IF NOT EXISTS notepage_ids_page ON notepage_ids(page);
CREATE VIRTUAL TABLE IF NOT EXISTS fts_voc USING fts5vocab(fts, 'row');
"""


def db_path():
    e = flags.get("PRINCIPIA_UNIFIED_DB")
    if e:
        return Path(e)
    from principia import corpus
    if flags.get("PRINCIPIA_CORPUS_INDEX"):  # a test or custom corpus: its own index next to it
        return Path(corpus.index_path()).with_name("unified.sqlite")
    return paths.data_path("unified_db", quiet=True)  # a worktree shares the main checkout's index


def available(path=None):
    p = Path(path or db_path())
    if not p.is_file():
        return False
    try:
        db = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
        try:
            row = db.execute("SELECT v FROM meta WHERE k='schema'").fetchone()
            return bool(row and row[0] == SCHEMA_VERSION and db.execute("SELECT 1 FROM records LIMIT 1").fetchone())
        finally:
            db.close()
    except sqlite3.Error:
        return False


# ---------------------------------------------------------------------- text helpers
def fold(s):
    return textfold.fts_text(s or "")


def terms_of(q, joined=False):
    """Query -> FTS terms (folded the same way as the index; stopwords and 1-letter words dropped)."""
    out = []
    c = textfold.canon(q or "")
    for w in re.findall(r"[\w]+", c):
        if (len(w) >= 2 or w.isdigit()) and w not in STOP and w not in out:
            out.append(w)
    if joined:  # a query made only of hyphenated words: pro-etale also finds "proetale" (#277). Mixed queries keep their
        # terms (adding "artinrees" to "Artin-Rees lemma Lean" pushed the expected hit from 1 to 4); only the match
        # expression gets these, never the phrase bonus
        hy = re.findall(r"(?<![\w-])[^\W\d_]+(?:-[^\W\d_]+)+(?![\w-])", c)
        if hy and all(w in {x for h in hy for x in h.split("-")} for w in out):
            for h in hy:
                j = h.replace("-", "")
                if j not in out:
                    out.append(j)
    return out


def _term(t):
    """One query term as an FTS5 expression. A term the tokenizer splits (erdos_1, pro-etale) becomes an AND of its
    parts, not a quoted phrase: phrase queries failed on the old detail=column body table, and the error used to empty the
    whole search."""
    parts = re.findall(r"[^\W_]+", t)  # the unicode61 tokenizer splits on "_" too
    if len(parts) <= 1:
        return '"' + t.replace('"', " ") + '"'
    return "(" + " AND ".join('"' + x + '"' for x in parts) + ")"


def qparse_split(q, filters=None):
    from principia import qparse
    return qparse.split(q, filters)


def _phrase(text):
    """One FTS5 phrase for operator text (folded like the index); "" when it has no word."""
    t = " ".join(re.findall(r"[^\W_]+", textfold.canon(text or "")))
    return '"' + t + '"' if t else ""


OWN_TOPICAL_W = 0.8  # our notes and work/ memos on a short topical query (eval row local:4faaaded1e, "tao collatz paper")
TOPICAL_TERMS = 3


def short_topical(q: str, filters: dict | None = None) -> bool:
    """A few plain words naming a topic (no id, file, number or Lean name, no kind/source/type/trust filter)."""
    if any((filters or {}).get(k) for k in ("kind", "type", "source", "trust")):
        return False
    if re.search(r"[\d_./#:\"]|[a-z][A-Z]", q):
        return False
    return 0 < len(terms_of(q)) <= TOPICAL_TERMS


def match_expr(terms, phrase=False):
    terms = [t for t in terms if t.strip()]
    if not terms:
        return ""
    if phrase:
        return '"' + " ".join(t.replace('"', " ") for t in terms) + '"'
    return " OR ".join(_term(t) for t in terms)


def chunk_spans(text, size=CHUNK, overlap=OVERLAP):
    """[(start, length)] windows of about `size` characters cut at whitespace, each overlapping the previous one."""
    out, i, n = [], 0, len(text)
    while i < n:
        j = min(n, i + size)
        if j < n:
            k = text.rfind("\n\n", i + size // 2, j)
            k = k if k > 0 else text.rfind(" ", i + size // 2, j)
            j = k if k > 0 else j
        out.append((i, j - i))
        if j >= n:
            break
        nxt = j - overlap
        sp = text.find(" ", nxt, j)
        i = sp + 1 if sp > 0 else j
    return out


def read_span(path, start, length):
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            return f.read()[start:start + length]
    except OSError:
        return ""


def around(text, terms, width=240):
    text = " ".join((text or "").split())
    low = textfold.canon(text)
    pos = [low.find(t) for t in terms if t and low.find(t) >= 0]
    start = max(0, (min(pos) if pos else 0) - width // 4)
    seg = text[start:start + width]
    return ("..." if start else "") + seg + ("..." if start + width < len(text) else "")


def norm_title(t):
    return re.sub(r"[^a-z0-9]", "", textfold.fold(t or ""))[:60]


_CITE = re.compile(r"^(?P<au>.*?)\s*\((?P<y>\d{4})\)\s*(?P<t>.+)$")


def first_author(title, source, authors):
    """Normalised surname of the first author ('' when unknown)."""
    a = authors[0] if authors else ""
    if not a and source == "corpus":
        m = _CITE.match(title or "")
        a = re.split(r",| and ", m.group("au"))[0] if m else ""
    a = textfold.fold(a).strip()
    return re.sub(r"[^a-z]", "", a.split()[-1]) if a.split() else ""


def author_tokens(title, source, authors):
    """Folded name tokens (>= 3 letters) of every author; for a corpus record without an authors list, those of the
    'Author, Author (year) Title' prefix. Surname-first and surname-last name orders both land in the same set."""
    names = list(authors or [])
    if not names and source == "corpus":
        m = _CITE.match(title or "")
        names = re.split(r",| and ", m.group("au")) if m else []
    out = set()
    for a in names:
        out |= {w for w in re.sub(r"[^a-z ]", " ", textfold.fold(a)).split() if len(w) >= 3}
    return out


def _tok_close(a, b):
    if a == b:
        return True
    if len(a) < 6 or len(b) < 6 or abs(len(a) - len(b)) > 1:
        return False
    if len(a) == len(b):
        return sum(x != y for x, y in zip(a, b)) <= 1
    a, b = sorted((a, b), key=len)
    return any(b[:i] + b[i + 1:] == a for i in range(len(b)))  # one letter dropped: Domenici / Dominici


def authors_overlap(x, y):
    return any(_tok_close(a, b) for a in x for b in y)


YEAR_WINDOW = 2          # journal vs preprint, Zenodo versions: same title, years this close
LONG_TITLE = 45          # normalised characters (norm_title caps at 60): a title this specific identifies the work in any year
SHORT_OK = 25            # below this a title is generic ("Collatz conjecture"): never a twin by title


def weak_twin(t, y1, a1, y2, a2):
    """Are two work records (same normalised title t, years y1/y2 or None, author-token sets a1/a2) the same work?"""
    if len(t) < SHORT_OK:
        return False
    known = bool(a1) and bool(a2)
    if known and not authors_overlap(a1, a2):
        return False
    if known:
        if y1 and y2:
            return abs(y1 - y2) <= YEAR_WINDOW or len(t) >= LONG_TITLE
        return len(t) >= LONG_TITLE  # a year is missing, authors and a long identical title agree
    # an author list is missing on one side (an oam/ccc card): only a long title in the same or adjacent year
    return len(t) >= 40 and bool(y1) and bool(y2) and abs(y1 - y2) <= 1


def paper_title(r):
    """The bare title of a work record (corpus titles are 'Author (year) Title. Venue')."""
    t = r.get("title") or ""
    if r.get("source") == "corpus":
        m = _CITE.match(t)
        if m:
            t = m.group("t")
            if ". " in t:
                t = t.rsplit(". ", 1)[0]
    return t


def short_cite(title, source="corpus", width=80):
    """'Terence Tao (2022) Almost all orbits ... values. Forum of Mathematics Pi' -> 'Tao 2022: Almost all orbits ...'."""
    m = _CITE.match(title or "") if source == "corpus" else None
    if not m:
        return (title or "")[:width]
    au = [a.strip() for a in m.group("au").split(",") if a.strip()]
    first = au[0].split()[-1] if au else ""
    t = m.group("t").rsplit(". ", 1)[0] if ". " in m.group("t") else m.group("t")
    return f"{first}{' et al.' if len(au) > 2 else ''} {m.group('y')}: {t}"[:width]


# ---------------------------------------------------------------------- Lean names as words
LEAN_ABBR = {"eq": "equal", "ne": "not equal", "iff": "if and only if", "le": "less equal", "lt": "less than",
             "ge": "greater equal", "gt": "greater than", "mem": "member", "comp": "composition", "inj": "injective",
             "surj": "surjective", "bij": "bijective", "symm": "symmetric", "refl": "reflexive", "trans": "transitive",
             "pow": "power", "mul": "multiplication", "div": "division", "neg": "negation", "inv": "inverse",
             "nat": "natural", "int": "integer", "rat": "rational", "fin": "finite", "card": "cardinality",
             "deriv": "derivative", "fun": "function", "prod": "product", "sq": "square", "sqrt": "square root",
             "dvd": "divides", "gcd": "greatest common divisor", "dim": "dimension", "iso": "isomorphism",
             "hom": "homomorphism", "mono": "monomorphism", "epi": "epimorphism", "proj": "projective"}
_CAMEL = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|\d+")


def lean_words(name):
    """'AlgebraicGeometry.eq_genericPoint_iff_finite_fibre' -> 'algebraic geometry eq generic point iff finite fibre
    equal if and only if': a declaration or file name as the words a person would type (CamelCase and snake_case
    split, common Lean abbreviations spelled out once). Indexed next to the name; the name itself stays the title."""
    words = [w.lower() for w in _CAMEL.findall(name or "")]
    exp = [LEAN_ABBR[w] for w in dict.fromkeys(words) if w in LEAN_ABBR]
    return " ".join(words + exp)


def lean_extra(name):
    """The words of lean_words(name) the fts tokenizer does not already get from the name itself (it splits snake_case
    and dots, not CamelCase): appended to the indexed title without doubling its length."""
    have = {w.lower() for w in re.findall(r"[^\W_]+", name or "")}
    return " ".join(w for w in dict.fromkeys(lean_words(name).split()) if w not in have)


def path_words(path):
    """'FormalConjectures/ErdosProblems/394.lean' -> 'erdos problems 394'; a Lean module path likewise. The first
    segment (the repo's root namespace, shared by thousands of declarations) is left out: it would only flatten idf."""
    parts = re.split(r"[/.]", re.sub(r"\.(lean|md|tex)$", "", path or ""))
    return lean_words(" ".join(parts[1:] if len(parts) > 1 else parts))


# ---------------------------------------------------------------------- signals and quality
TIER_Q = {"A": 1.0, "B": 0.8, "C": 0.55, "D": 0.2}
TRUST_Q = {"refereed": 0.7, "reviewed": 0.7, "lean-checked": 0.7, "internal": 0.6, "curated": 0.55,
           "lean-claimed": 0.55, "preprint": 0.45, "unreviewed": 0.4, "ai-written": 0.35}
FLAG_PENALTY = 0.15
NOMINAL_Q = 0.92  # quality factor for a paper at a 'nominal' venue (one that has published a refereed full-proof claim)
NOMINAL_FLAG = "nominally peer-reviewed"  # a label, not a penalty: the claim is already tier D
# a query naming Lean ("... Lean", "Lean statement that ...") asks for a formal artefact: declarations, Lean files
# and Lean packages get this extra share, so a note or a paper card that merely mentions the same words does not outrank them
# (0.3 -> 0.5, 19 Dec: erd's Barina 2025 library card, text score 20.2, outranked fc's collatz_conjecture_of_le_two_pow_71, 16.2,
# for "Lean statement that the Collatz conjecture holds below 2^71"; row local:bcfe7330d6)
LEAN_INTENT = 0.5
CLAIM_W = 0.6  # score factor for a full-proof claim (demotion())
PR_SHARE = 0.25  # PageRank's weight inside quality() (tier gets 0.75 - PR_SHARE); applied at query time, no rebuild
PRIOR_QW = 2.5  # quality weight for ./p prior's claim searches (corpus.unified_prior): "is this known?" favours vouched work
DEC_BONUS = 3.0  # per short decimal of the query (0.84, 6.14) a record holds as a phrase ("0 84"): the tokenizer splits it
# queue-task / audit / feed notes ("Formalize a claim: ...", "Find the missing step: ...", "Outside news ...", the
# auditors' and coordinator's roll-up "fold" digests that mention every line of work) are
# near-identical in their thousands: each matches a topic's words and crowds the papers out. TEMPLATE_W scales their
# score (query time, no rebuild). pa:* pages and artifacts repeat one theorem under several near-identical titles: at
# most PA_CAP lead the first PA_TOP hits (the rest follow, none dropped) unless the query filters to pa.
TEMPLATE_RE = re.compile(r"^(Find the missing step|Formalize a claim|Resolve the remaining|Prove it in Lean|Note verification|"
                         r"Support audit|Adversarial audit|Check the claims|Outside news|Poller monitor|Historian \d|"
                         r"Audit \(Big Proof\)|\[auditor-\w+\] coordinator fold|\[coordinator\] hourly fold)", re.I)
TEMPLATE_W = 0.4
from principia.fringe import FRINGE_W  # noqa: E402  fringe hits score x this (value and measured reason: principia/fringe.py)
PA_CAP = 2
PA_TOP = 10
# proofatlas writes one result twice, as pa:sources/<slug> and pa:formalizations/<slug> with one title: one work, one hit.
PA_PAIR_RE = re.compile(r"^pa:(?:sources|formalizations)/(.+)$")
# an ai-written page titled with a topic's words matches them better than any paper (title weight, short record): it
# scores just under the best refereed work that is on the topic too (text score at least LOWTRUST_NEAR of the page's),
# never above it. 0 = off. Row local:34dcfa7863 (two pa pages above Wirsching 2003).
LOWTRUST_NEAR = 0.75
# a record holding every word of a long query (COORD_TERMS or more) scores x (1 + COORD): without it a title sharing
# two words ("spectral radius") beat the paper that has all six (row corpus:017a833a5f). 0 = off.
COORD = 0.02
COORD_TERMS = 5
# for a query that writes a formula with symbols, a title holding TITLE_RUN_LEN consecutive terms of it ("floor sqrt 3"
# of "iterating n to floor(n√3)") names that formula: its score x (1 + TITLE_RUN) (#531). Prose queries get none: it
# lifted an AI-written page over the refereed paper whose title only has stopwords between the same words.
TITLE_RUN = 0.08
TITLE_RUN_LEN = 3
FORMULA_RE = re.compile("[√∛⌊⌈∑∏∫]")


def title_runs(q, terms):
    """The phrases a title must hold one of to get TITLE_RUN; [] unless the query writes a formula."""
    if not FORMULA_RE.search(q):
        return []
    n = TITLE_RUN_LEN
    return [p for i in range(len(terms) - n + 1) if (p := _phrase(" ".join(terms[i:i + n])))]


def pa_pair_key(rid):
    """'pa-pair:<slug>' for either page of a proofatlas pair, else None."""
    m = PA_PAIR_RE.match(rid)
    return "pa-pair:" + m.group(1) if m else None


def cap_low_trust(res):
    """[(score, text score, row)] with each ai-written record held just under the best-scoring refereed (or reviewed)
    work whose text score is comparable (>= LOWTRUST_NEAR of its own). A claimant is no such work."""
    if not LOWTRUST_NEAR:
        return res
    good = [(sc, ts) for sc, ts, r in res if r["kind"] == "work" and demotion(r["signals"]) == 1.0
            and (r["trust"] or "").split(" ")[0] in ("refereed", "reviewed")]
    # good by text score, highest first, with the running max of their scores: the cap of a text score t is the running
    # max at the last good work with gts >= t (one bisect per ai-written row instead of a pass over every good work)
    good.sort(key=lambda x: -x[1])
    keys = [-gts for _g, gts in good]
    runmax, m = [], None
    for g, _gts in good:
        m = g if m is None or g > m else m
        runmax.append(m)
    out = []
    for sc, ts, r in res:
        if (r["trust"] or "").split(" ")[0] == "ai-written":
            k = bisect.bisect_right(keys, -(LOWTRUST_NEAR * ts))  # good[:k] are those with gts >= LOWTRUST_NEAR * ts
            cap = runmax[k - 1] if k else None
            if cap is not None and sc > cap - 0.001:
                sc = cap - 0.001
        out.append((sc, ts, r))
    return out

HQ_K = 300  # second candidate pool: best keyword matches among the high-quality papers (HQ_SQL), merged before reranking
HQ_SQL = ("r.kind='work' AND r.source='corpus' AND json_extract(r.signals,'$.tier')='A' AND "
          "json_extract(r.signals,'$.on_topic')=1 AND json_extract(r.signals,'$.cited_by_others')>=1")
STATUS_K = 3  # pinned most-cited papers for a claim-shaped query (Index.status_pins)
STATUS_NOTE = "the conjecture is open (no accepted proof); pinned as one of the most-cited on-topic refereed papers"  # fallback


def status_note():
    """The snippet of a pinned status hit: the status comes from the collatz-conjecture concept (work/lit/concepts.jsonl, one
    place to keep it current), the rest is fixed. Falls back to STATUS_NOTE when the concept has no status."""
    from principia import concepts
    st = concepts.status_line("concept:collatz-conjecture")
    return f"the conjecture is {st}; pinned as one of the most-cited on-topic refereed papers" if st else STATUS_NOTE
TRIAGE_PENALTY = 0.05  # records first seen in a free refresh and not yet triaged (work/corpus/triage.json)


def paper_signals(key, papers, prmax):
    """Credibility signals of a corpus paper from papers.tsv (build_public.py)."""
    row = papers.get(key) or {}
    if not row:
        return {}

    def num(k, f=int):
        try:
            return f(row.get(k) or 0)
        except ValueError:
            return 0
    s = {"tier": row.get("tier") or "", "pagerank": num("pagerank", float), "pagerank_plain": num("pagerank_plain", float),
         "pagerank_norm": round(math.sqrt(num("pagerank", float) / prmax), 4) if prmax else 0.0,
         "cited_by_others": num("in_corpus_cited_by_others"), "cited_by": num("in_corpus_cited_by"),
         "cites": num("in_corpus_cites"), "cited_by_count": num("cited_by_count"),
         "machine_checked": row.get("machine_checked") == "True", "claims_full_proof": row.get("claims_full_proof") == "True"}
    return s


def work_credibility(rec, s, nominal=None):
    """Source-independent credibility of a work record (ranking round 2, principia/credibility.py), folded into s:
    claims_full_proof from its own title/abstract (any tier, any source); for corpus papers a venue class ('repository':
    not refereed, whatever OpenAlex says; 'low-bar': a documented no-review publisher) and the tier recomputed from
    both (D claims, A refereed at a real venue, B machine-checked, C the rest). papers.tsv's tier is kept as tier_build.
    A refereed journal paper (venue class '') that claims a full proof gets nominal_review (red flag "nominally
    peer-reviewed"); `nominal` ({nominal_key: record ids}, credibility.nominal_venues) marks the venue 'nominal' with the
    evidence ids for the venue's other papers (a mild quality demotion, NOMINAL_Q; no tier change)."""
    from principia import credibility
    ex = rec.get("extra") or {}
    title = paper_title(rec)
    bare, notice = title_notice(title)
    if notice:
        s[notice] = True
    cfp = credibility.claims_full_proof(bare, rec.get("text") or "")
    s["claims_full_proof"] = bool(cfp or s.get("triage") == "claims-proof")
    if rec.get("source") == "corpus" and s.get("tier"):
        vc = credibility.venue_class(ex.get("doi") or "", credibility.venue_of(rec.get("title") or ""))
        if vc:
            s["venue"] = vc
        refereed = rec.get("trust") == "refereed" and vc == ""
        nk = credibility.nominal_key(ex.get("doi") or "", credibility.venue_of(rec.get("title") or ""))
        if refereed and nominal and nk in nominal:
            s["venue"] = "nominal"
            s["nominal_evidence"] = nominal[nk][:5]
        if refereed and s["claims_full_proof"] and s.get("triage") != "claims-proof":
            s["nominal_review"] = True
        s["tier_build"] = s["tier"]
        s["tier"] = "D" if s["claims_full_proof"] else "A" if refereed else "B" if s.get("machine_checked") else "C"
    return s


def red_flags(rec, s):
    """Small rules list -> ['claims full proof', ...] (shown next to the hit, never a drop)."""
    f = []
    if s.get("claims_full_proof") or s.get("grp_claims"):
        f.append("claims full proof")
    if s.get("retracted") or s.get("grp_retracted"):
        f.append("retracted")
    if s.get("venue") == "low-bar":
        f.append("venue: low-bar publisher")
    if s.get("nominal_review"):
        f.append(NOMINAL_FLAG)
    if s.get("off_sense"):
        f.append("other sense: " + s["off_sense"])
    if s.get("triage") == "offtopic":
        f.append("triaged off-topic")
    if rec.get("kind") == "work" and s.get("cited_by", 0) > 0 and s.get("cited_by_others", 0) == 0:
        f.append("cited only by its own authors")
    if rec.get("kind") == "work" and rec.get("source") == "corpus" and not s.get("cites") and not s.get("cited_by") \
            and s.get("tier") in ("C", "D"):
        f.append("no citation links in corpus")
    return f


def quality(rec, s):
    """[0, 1] reading weight. Papers with signals: 0.5*tier + 0.25*sqrt(pagerank/max) + 0.25*min(1, log1p(cited_by_others)
    / log1p(20)); others: by trust (TRUST_Q, default 0.5). Minus FLAG_PENALTY per red flag; an off-topic sense x0.3."""
    if s.get("tier"):
        q = 0.5 * TIER_Q.get(s["tier"], 0.5) + 0.25 * s.get("pagerank_norm", 0) + \
            0.25 * min(1.0, math.log1p(s.get("cited_by_others", 0)) / math.log1p(20))
    elif rec.get("kind") == "internal":
        q = TRUST_Q["internal"]  # our own notes and memos: neutral-plus, whatever their review state
    else:
        q = TRUST_Q.get((rec.get("trust") or "").split(" ")[0], 0.5)
    q -= FLAG_PENALTY * len([x for x in s.get("red_flags", []) if not x.startswith(("other sense", "venue:", NOMINAL_FLAG))])
    if s.get("venue") == "nominal" and not s.get("claims_full_proof"):
        q *= NOMINAL_Q
    if s.get("triage") == "untriaged":
        q -= TRIAGE_PENALTY
    if s.get("off_sense"):
        q *= 0.3
    return round(max(0.0, min(1.0, q)), 4)


NAME_DF = 2  # a query word that this few paper titles hold names its record: no claim demotion for it (names_it)


def group_member_signals(members):
    """[(id, kind, trust, source, own signals)] of one same_as group -> [(id, signals, quality)]: a full-proof claim or
    retraction of any member flags them all, a member without paper signals takes the paper's quality. Shared by
    Builder.group_signals and the public projection (unified_export), which runs it on signals without triage."""
    claims = any(m[4].get("claims_full_proof") for m in members)
    retracted = any(m[4].get("retracted") for m in members)
    paper = next((m for m in members if m[4].get("tier")), None)
    pq = quality({"kind": "work", "trust": paper[2]}, paper[4]) if paper else None
    out = []
    for rid, kind, trust, source, own in members:
        s = dict(own)
        if claims and not s.get("claims_full_proof"):
            s["grp_claims"] = True
        if retracted and not s.get("retracted"):
            s["grp_retracted"] = True
        if pq is not None and not s.get("tier"):
            s["grp_quality"] = pq
        s["red_flags"] = red_flags({"kind": kind, "source": source}, s)
        out.append((rid, s, s["grp_quality"] if "grp_quality" in s else quality({"kind": kind, "trust": trust}, s)))
    return out


def names_it(title, named):
    """True when the title holds one of the `named` query words (whole word, case and accents folded)."""
    w = set(re.findall(r"\w+", textfold.canon(title or "")))
    return any(t in w for t in named)


def demotion(signals_json):
    """Score factor for records whose own claim makes them unlikely reading: an outright proof/disproof claim of the
    conjecture (own or of a same_as twin) x CLAIM_W. Decisive on purpose: such a record leads only when the query
    names it (author, exact title), not on a literal 'proof of the Collatz conjecture' match. 1.0 otherwise."""
    if signals_json and ('"claims_full_proof": true' in signals_json or '"grp_claims": true' in signals_json):
        return CLAIM_W
    return 1.0


# ---------------------------------------------------------------------- internal sources
NOTE_FTS_MAX = 60000  # notes are indexed nearly whole (the prior check must see terms and constants deep in long notes)
NOTES_SIG = "pages6"  # srcsig of the notes source: bump to force one full re-ingest (extra fields changed; pages6: statement children, #523)
WORK_SIG = "kids1"  # in the work srcsig: a change re-ingests every file (kids1: statement children, #523)
# Statement children of notes, oam manuscripts and work/ files (principia/children.py, #523). They live in their own fts
# table (cfts), outside `fts` and the partitioned tables, so no other record's idf, lengths or df move.
CHILD_SOURCES = ("notes", "oam", "work")
CHILD_SQL = "source IN ('notes','oam','work') AND kind='statement'"
# A child's keyword score counts for CHILD_W. cfts is a separate fts table of short, statement-only rows, so its idf and
# lengths are not comparable with `fts` and a one-line theorem titled with the query's words outscores the paper itself
# (23 Dec, four eval rows: "tao collatz paper" lost Tao 2022 to Lean lemmas). The hit is still collapsed into the parent's
# work, so a child that wins on its own words still heads it. All four rows hold for CHILD_W in about 0.75..0.85.
CHILD_W = 0.8
NOTE_EXPORT_FIELDS = ("id", "title", "authors", "date", "channel", "key_terms")  # a public export may carry these (+ links to ids); never the text
_LEAN_NAME = re.compile(r"\b[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)+\b")
_FILE_EXT = ("md", "py", "lean", "json", "tsv", "txt", "toml", "sh", "tex", "pdf", "com", "org", "io", "net")
_WORD = re.compile(r"[a-z][a-z0-9]{4,}")
_STEM_DB = []


def stem_words(words):
    """{word: porter stem} as the fts tokenizer sees it (one tiny in-memory fts5 table, rows deleted again)."""
    words = list(dict.fromkeys(words))
    if not words:
        return {}
    if not _STEM_DB:
        d = sqlite3.connect(":memory:")
        d.execute("CREATE VIRTUAL TABLE t USING fts5(w, tokenize='porter unicode61')")
        d.execute("CREATE VIRTUAL TABLE tv USING fts5vocab(t, 'instance')")
        _STEM_DB.append(d)
        atexit.register(d.close)  # the cached in-memory stemmer connection: closed at exit, no ResourceWarning
    d = _STEM_DB[0]
    d.executemany("INSERT INTO t(rowid, w) VALUES(?,?)", list(enumerate(words, 1)))
    out = {words[doc - 1]: term for term, doc in d.execute("SELECT term, doc FROM tv")}
    d.execute("DELETE FROM t")
    return out


KEY_TERM_MAX = 100  # a longer "term" is a run-on (an o/e parity string of 1,500 chars in 94 notes, 31 Dec), not a term


def clean_key_terms(terms):
    """key_terms without entries over KEY_TERM_MAX characters (str or list in, list out)."""
    if isinstance(terms, str):
        terms = [terms]
    return [t for t in terms if isinstance(t, str) and 0 < len(t) <= KEY_TERM_MAX]


def key_terms(title, body, df, n_docs, k=8):
    """A bag of the note's most telling terms, no LLM: Lean names, long decimal constants, and the words with the best
    tf*idf (df: {porter stem: documents holding it}). Not sentences: safe to export without the body."""
    from principia import corpus
    text = f"{title}\n{body}"
    lean = {}
    for m in _LEAN_NAME.finditer(text):
        w = m.group(0)
        if w.rsplit(".", 1)[-1].lower() in _FILE_EXT or not (re.search(r"[A-Z]", w) or "_" in w):
            continue
        lean[w] = lean.get(w, 0) + 1
    consts = [c for c in corpus.constants_of(text) if "." in c and sum(ch.isdigit() for ch in c) >= 7]
    low = re.sub(r"\bn-[0-9a-f]{6,}\b|https?://\S+|`", " ", text.lower())
    tf = {}
    for w in _WORD.findall(low):
        if w not in STOP:
            tf[w] = tf.get(w, 0) + 1
    st = stem_words(tf)
    scored = []
    for w, c in tf.items():
        d = df(st.get(w, w))
        if d:
            scored.append((-(1 + math.log(c)) * math.log((n_docs + 1) / d), w))
    scored.sort()
    out = [w for w, _ in sorted(lean.items(), key=lambda kv: (-kv[1], kv[0]))[:3]] + consts[:2]
    out += [w for _, w in scored if len(w) <= KEY_TERM_MAX][:k - len(out)]
    return clean_key_terms(out)[:k]


def note_page_records(cache, name):
    """internal/note records of ONE cached notes page (or single-note side-cache file)."""
    from principia import internal_prior
    from principia.litsrc.base import record
    for r in internal_prior.page_notes(cache, name):
        body = r["body"]
        rec = record("notes", r["id"], "internal", "note", trust="unreviewed", title=r["title"] or r["id"],
                     text=body[:NOTE_FTS_MAX], date=(r.get("date") or "")[:10] or None, authors=[r["author"]], local_only=True,
                     tags=[r["channel"]] if r.get("channel") else [],
                     extra={"channel": r.get("channel"), "dt": r.get("date"), "page": name,
                            "consts": internal_prior.sig_consts(body)})
        rec["ids"] = {"principia": [r["id"]]}
        rec["mentions"] = idents.find_all(body, ("doi", "arxiv", "oeis", "principia", "stacks", "github"))
        rec["_full"] = body
        rec["fts_max"] = NOTE_FTS_MAX
        yield rec


def note_records():
    """internal/note records from the fetched notes pages (first copy of each id wins)."""
    from principia import internal_prior
    cache = internal_prior.cache_dir()
    if not Path(cache).is_dir():
        return
    seen = set()
    for name in internal_prior.page_sigs(cache):
        for rec in note_page_records(cache, name):
            if rec["id"] not in seen:
                seen.add(rec["id"])
                yield rec


def exportable_note(row):
    """The part of a notes record a public export may carry: title, authors, date, channel tag, key terms, links to ids.
    Never the text (bodies stay local_only)."""
    ex = json.loads(row["extra"] or "{}") if not isinstance(row["extra"], dict) else row["extra"]
    au = json.loads(row["authors"] or "[]") if isinstance(row["authors"], str) else row["authors"]
    return {"id": row["id"], "title": row["title"], "authors": au, "date": row["date"], "channel": ex.get("channel"),
            "key_terms": ex.get("key_terms") or []}


def work_root():
    """work/ of the main checkout when this is a worktree (the index lives there too), else this checkout's."""
    e = flags.get("PRINCIPIA_UNIFIED_WORK")
    if e:
        return Path(e)
    d = paths.data_root() / "work"
    return d if d.is_dir() else paths.ROOT / "work"


def work_files(root=None):
    root = Path(root or work_root())
    if not root.is_dir():
        return
    for dp, dns, fns in os.walk(root):
        rel = os.path.relpath(dp, root)
        if any(rel == s or rel.startswith(s + "/") for s in WORK_SKIP):
            dns[:] = []
            continue
        dns[:] = sorted(d for d in dns if not d.startswith((".", "__")))
        for fn in sorted(fns):
            if fn.endswith(WORK_EXT):
                yield Path(dp) / fn


def work_record(path, root=None):
    from principia.litsrc.base import record
    root = Path(root or work_root())
    rel = os.path.relpath(path, root)
    try:
        text = Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    head = next((l.lstrip("# ").strip() for l in text.splitlines() if l.startswith("#")), "")
    lean = rel.endswith(".lean")
    rec = record("work", rel, "internal", "lean-file" if lean else "memo", trust="internal",
                 title=f"work/{rel}" + (f" — {head[:100]}" if head and not lean else ""), text=text[:TEXT_MAX],
                 tags=[rel.split("/")[0]] if "/" in rel else [], url=f"work/{rel}")
    rec["ids"] = {}
    rec["mentions"] = idents.find_all(text[:BODY_MAX], ("doi", "arxiv", "oeis", "principia", "stacks", "github"))
    rec["_body"] = (str(path), TEXT_MAX) if len(text) > TEXT_MAX else None
    return rec


# ---------------------------------------------------------------------- build
def _ids_of(rec):
    ids = dict(rec.get("ids") or {})
    ids = idents.merge(ids)
    ex = rec.get("extra") or {}
    for k, sch in (("doi", "doi"), ("arxiv", "arxiv"), ("openalex", "openalex"), ("zenodo", "zenodo"), ("isbn", "isbn"),
                   ("lean_name", "lean")):
        if ex.get(k):
            idents.add(ids, sch, ex[k])
    for l in rec.get("links") or []:
        if l["rel"] == "same_as" and ":" in l["target"]:
            sch, v = l["target"].split(":", 1)
            sch = {"oa": "openalex"}.get(sch, sch)
            if sch in idents.SCHEMES:
                idents.add(ids, sch, v)
    if rec["source"] == "stacks" and rec["kind"] == "statement":
        idents.add(ids, "stacks", rec["id"].split(":", 1)[1])
    if rec.get("url") and rec["kind"] in ("work", "formal"):
        for sch in ("github", "arxiv", "doi"):
            if idents.SCHEMES[sch].find.search(rec["url"]) and not ids.get(sch):
                idents.add(ids, sch, rec["url"])
    if rec["source"] == "reservoir":
        idents.add(ids, "github", "github.com/" + rec["id"].split(":", 1)[1])
    return ids


_XREF_PREFIX = {"zbmath": "zbl", "github": "gh"}


def xref_rows(cid, ids):
    """[(cid, other CURIE, origin)]: the record's own id (`own`) and every external id it carries (`ext`), as CURIEs.
    Schemes without a CURIE prefix (s2, orcid, lean: Lean names need a package) are left to idmap."""
    from principia.litkit import curie
    out, seen = [], set()
    for sch, vs in sorted((ids or {}).items()):
        for v in vs:
            c = curie.decode(f"{_XREF_PREFIX.get(sch, sch)}:{v}") if sch != "principia" else curie.decode(v)
            if c and c.prefix in curie.BY:
                e = curie.encode(c)
                if e not in seen:
                    seen.add(e)
                    out.append((cid, e, "own" if e == cid else "ext"))
    if cid and cid not in seen:
        out.insert(0, (cid, cid, "own"))
    return out


def norm_target(dst):
    """A link target as a record id where one exists: `principia:n-<hex>` (the id scheme a note mentions another by) is
    the record `notes:n-<hex>`. Parts (`principia:m-`), Lean ledger entries (`lean-`) and thinking threads (`think-`)
    become `parts:<id>` in finish_links() once the index holds that part's stub record (principia/partstubs.py)."""
    if dst.startswith("principia:n-"):
        return "notes:" + dst[len("principia:"):]
    return dst


def is_child(rec):
    return rec["kind"] == "statement" and rec["source"] in CHILD_SOURCES


def _parent(rec):
    for l in rec.get("links") or []:
        if (rec["source"] in ("corpus", "github") or is_child(rec)) and l["rel"] == "part_of":
            return l["target"]
        if rec["source"] == "stacks" and l["rel"] == "formalizes":
            return l["target"]
    return None


def _digest(recs):
    h = hashlib.sha256()
    for r in recs:
        h.update(json.dumps({k: v for k, v in r.items() if not k.startswith("_")}, sort_keys=True, default=str).encode())
    return h.hexdigest()


class Builder:
    def __init__(self, path, log=print):
        self.path = str(path)
        self.log = log
        self.warnings: list[str] = []
        self.allow_shrink: set[str] = set()
        os.makedirs(os.path.dirname(self.path) or ".", exist_ok=True)
        self.db = sqlite3.connect(self.path)
        self.db.execute("PRAGMA journal_mode=WAL")
        old = None
        try:
            old = self.db.execute("SELECT v FROM meta WHERE k='schema'").fetchone()
        except sqlite3.Error:
            pass
        if old and old[0] != SCHEMA_VERSION:
            log(f"index: {self.path} has schema {old[0]}, this code needs {SCHEMA_VERSION}: deleting it and rebuilding "
                f"from scratch (one time, a few minutes)")
            self.db.close()
            os.remove(self.path)
            self.db = sqlite3.connect(self.path)
        if not self.db.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
            self.db.execute("PRAGMA journal_mode=DELETE")
            self.db.execute("PRAGMA page_size=8192")  # fewer half-empty overflow pages for ~1 KB texts
            self.db.execute("VACUUM")
            self.db.execute("PRAGMA journal_mode=WAL")
        from principia import unified_parts  # partitioned index (flag PRINCIPIA_INDEX=v2 at build, or already built)
        self.parts = unified_parts.build_wanted(self.db)
        self.db.executescript(SCHEMA)
        self.db.execute("INSERT OR REPLACE INTO meta VALUES('schema',?)", (SCHEMA_VERSION,))
        if self.parts:
            unified_parts.schema(self.db)
        self.log = log
        self._papers = None

    # -- signals
    def papers(self):
        if self._papers is None:
            from principia import corpus
            try:
                p = corpus.papers()
                prmax = corpus._CACHE.get("prmax") or 1.0
            except Exception as e:  # noqa: BLE001
                self.log(f"index: WARNING: corpus.papers() failed ({type(e).__name__}: {e}); papers lose their tier/PageRank signals")
                self.warnings.append("corpus signals")
                p, prmax = {}, 1.0
            self._papers = (p, prmax)
        return self._papers

    def triage(self):
        if getattr(self, "_triage", None) is None:
            from principia import corpus_refresh
            self._triage = corpus_refresh.load_triage()
        return self._triage

    def nominal_venues(self):
        """Venues (DOI prefix + venue name) with a refereed full-proof claim in the corpus, with the claim ids."""
        if getattr(self, "_nominal", None) is None:
            from principia import corpus, credibility
            rows = []
            try:
                with open(corpus.index_path(), encoding="utf-8") as f:
                    for line in f:
                        r = json.loads(line) if line.strip() else {}
                        rows.append(("corpus:" + str(r.get("key")), r.get("citation"), r.get("abstract"),
                                     (r.get("ids") or {}).get("doi") or "", r.get("refereed") == "y"))
            except (OSError, ValueError) as e:
                self.log(f"index: WARNING: nominal venues unavailable ({type(e).__name__}: {e})")
            self._nominal = credibility.nominal_venues(rows)
        return self._nominal

    def signals(self, rec):
        s = {}
        if rec["source"] == "corpus" and rec["kind"] == "work":
            p, prmax = self.papers()
            s = paper_signals(rec["id"].split(":", 1)[1], p, prmax)
            from principia import ontopic
            r = {"citation": rec["title"], "abstract": rec["text"], "seed": (rec.get("extra") or {}).get("seed")}
            if ontopic.off_sense_record(r):
                s["off_sense"] = "Collatz-Wielandt"
            s["on_topic"] = ontopic.on_topic_record(r)
            from principia import corpus_refresh
            t = corpus_refresh.triage_signal(rec["id"].split(":", 1)[1], self.triage())
            if t and t != "done":
                s["triage"] = t
                if t == "claims-proof":
                    s["claims_full_proof"] = True
        if rec["kind"] == "work":
            work_credibility(rec, s, self.nominal_venues())
        ex = rec.get("extra") or {}
        if rec["source"] == "stacks" and rec["kind"] == "formal":
            s["review"] = ex.get("core_or_frontier")
        elif rec["source"] == "aac":
            s["review"] = "Sutherland-verified; fidelity unsettled"
        elif rec["source"] == "sc" and ex.get("verdict"):
            s["review"] = "AI-curated verdict: " + ex["verdict"]
        elif rec["source"] == "md" and ex.get("status_text"):
            s["review"] = ex["status_text"]
        s["red_flags"] = red_flags(rec, s)
        return s

    # -- delete
    def delete_where(self, where, args):
        rids = [r[0] for r in self.db.execute(f"SELECT id FROM records WHERE {where}", args)]
        for t in ("fts", "cfts"):
            self.db.execute(f"DELETE FROM {t} WHERE rowid IN (SELECT rowid FROM records WHERE {where})", args)
        if self.parts:
            from principia import unified_parts
            unified_parts.delete_where(self.db, where, args)
        for i in range(0, len(rids), 500):
            part = rids[i:i + 500]
            qm = ",".join("?" * len(part))
            self.db.execute(f"DELETE FROM links WHERE src IN ({qm})", part)
            self.db.execute(f"DELETE FROM idmap WHERE rid IN ({qm})", part)
            self.db.execute(f"DELETE FROM xref WHERE cid IN (SELECT cid FROM records WHERE id IN ({qm}))", part)
        self.db.execute(f"DELETE FROM records WHERE {where}", args)
        return rids

    def clear_source(self, name, recs):
        """Delete a source's records before it is re-inserted. Records imported from the public snapshot (#282,
        unified_export) go only when the local source now has the same id: local wins, and a source with no local
        data keeps its snapshot records."""
        if "from_snapshot" not in {r[1] for r in self.db.execute("PRAGMA table_info(records)")}:
            return self.delete_where("source=?", (name,))
        self.delete_where("source=? AND from_snapshot=0", (name,))
        ids = [r["id"] for r in recs]
        for i in range(0, len(ids), 500):
            part = ids[i:i + 500]
            self.delete_where(f"from_snapshot=1 AND id IN ({','.join('?' * len(part))})", part)

    def drop_body(self, path):
        self.db.execute("DELETE FROM body WHERE rowid IN (SELECT rowid FROM chunks WHERE path=?)", (path,))
        self.db.execute("DELETE FROM chunks WHERE path=?", (path,))
        self.db.execute("DELETE FROM files WHERE path=?", (path,))

    # -- insert
    def insert(self, rec, statements="", stmt_raw=""):
        for k in ("date", "url", "title", "text", "status", "trust", "updated"):
            v = rec.get(k)
            if isinstance(v, (list, tuple)):
                rec[k] = str(v[0]) if v else None
            elif v is not None and not isinstance(v, str):
                rec[k] = str(v)
        s = self.signals(rec)
        ids = _ids_of(rec)
        q = quality(rec, s)
        from principia.litsrc.base import cid_of
        cid = rec.get("cid") or cid_of(rec["source"], rec["id"].split(":", 1)[1])
        yr = None
        if rec.get("date") and str(rec["date"])[:4].isdigit():
            yr = int(str(rec["date"])[:4])
        self.db.execute("DELETE FROM cfts WHERE rowid IN (SELECT rowid FROM records WHERE id=?)", (rec["id"],))
        if self.parts:  # a record id inserted twice replaces the first: drop the first one's partition rows too
            from principia import unified_parts
            unified_parts.delete_where(self.db, "id=?", (rec["id"],))
        cur = self.db.execute(
            "INSERT OR REPLACE INTO records(id,source,kind,subkind,trust,status,title,text,url,date,year,authors,tags,ids,"
            "signals,quality,local_only,extra,parent,grp,cid) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (rec["id"], rec["source"], rec["kind"], rec["subkind"], rec["trust"], rec["status"], rec["title"],
             (rec["text"] or "")[:STORE_MAX], rec.get("url"), rec.get("date"), yr, json.dumps(rec.get("authors") or []),
             json.dumps(rec.get("tags") or []), json.dumps(ids) if ids else None, json.dumps(s) if any(s.values()) else None, q, int(bool(rec.get("local_only"))),
             json.dumps({k: v for k, v in (rec.get("extra") or {}).items() if v not in (None, "", [], {})}, default=str),
             _parent(rec), rec["id"], cid))
        rowid = cur.lastrowid
        if is_child(rec):
            self.db.execute("INSERT INTO cfts(rowid,title,text,statements,tags) VALUES(?,?,?,?,?)",
                            (rowid, fold(rec["title"] or ""), fold((rec["text"] or "")[:TEXT_MAX]), "",
                             fold(rec.get("_fts_tags") or "")))
        elif rec["source"] not in STUB_SOURCES:  # stubs are graph nodes: in no search table (they shifted idf and lengths: 2 eval rows)
            ftitle, ftags = rec["title"] or "", " ".join(map(str, rec.get("tags") or []))
            if rec["kind"] == "formal" or rec.get("subkind") == "lean-file":
                # a declaration is found by what its name says, and by the file it lives in
                ex = rec.get("extra") or {}
                ftitle += " " + lean_extra((ex.get("lean_name") or rec["title"] or "").split(":")[-1] if rec["kind"] == "formal"
                                           else os.path.basename(rec["id"]))
                ftags += " " + path_words(ex.get("module") or rec["id"].split(":", 1)[-1])
            ftags += " " + (rec.get("_fts_tags") or "")
            self.db.execute("INSERT INTO fts(rowid,title,text,statements,tags) VALUES(?,?,?,?,?)",
                            (rowid, fold(ftitle), fold((rec["text"] or "")[:rec.get("fts_max", TEXT_MAX)]), fold(statements),
                             fold(ftags)))
            if self.parts:
                from principia import unified_parts
                unified_parts.add(self.db, rowid, rec, fold(ftitle), fold((rec["text"] or "")[:rec.get("fts_max", TEXT_MAX)]),
                                  fold(statements), fold(ftags), stmt_raw, (rec["text"] or "")[:rec.get("fts_max", TEXT_MAX)])
        links = [(rec["id"], l["rel"], norm_target(l["target"])) for l in rec.get("links") or []]
        for sch, vs in (rec.get("mentions") or {}).items():
            links += [(rec["id"], "mentions", norm_target(f"{sch}:{v}")) for v in vs if not idents.SCHEMES[sch].local_only]
        links = [] if is_child(rec) else list(dict.fromkeys(links))  # a child's parent is its column, not an edge
        if links:
            self.db.executemany("INSERT INTO links VALUES(?,?,?)", links)
        rows = [(sch, v, rec["id"]) for sch, vs in ids.items() for v in vs]
        if rows:
            self.db.executemany("INSERT INTO idmap VALUES(?,?,?)", rows)
        if cid and not is_child(rec):  # the child's own cid is records.cid
            self.db.executemany("INSERT OR IGNORE INTO xref VALUES(?,?,?)", xref_rows(cid, ids))
        return rowid

    def add_body(self, rid, path, skip=0):
        """Chunk a body file (from character `skip`) for record rid, unless its signature is unchanged."""
        try:
            st = os.stat(path)
        except OSError:
            return 0
        old = self.db.execute("SELECT mtime_ns,size,rid FROM files WHERE path=?", (path,)).fetchone()
        if old and old[0] == st.st_mtime_ns and old[1] == st.st_size and old[2] == rid:
            return 0
        self.drop_body(path)
        try:
            text = Path(path).read_text(encoding="utf-8", errors="replace")[:BODY_MAX]
        except OSError:
            return 0
        n = 0
        for a, ln in chunk_spans(text):
            if a + ln <= skip:
                continue
            c = self.db.execute("INSERT INTO chunks(rid,path,start,len) VALUES(?,?,?,?)", (rid, path, a, ln))
            self.db.execute("INSERT INTO body(rowid,text) VALUES(?,?)", (c.lastrowid, fold(text[a:a + ln])))
            n += 1
        self.db.execute("INSERT OR REPLACE INTO files VALUES(?,?,?,?)", (path, st.st_mtime_ns, st.st_size, rid))
        return n

    # -- per source
    def records_of(self, name):
        if name == "work":
            return None  # per file, see sync_work
        if name == "erd":  # no live lit source: the erdosproblems.ai pages are read by principia/erdosai.py only
            from principia import erdosai

            return list(erdosai.records())
        if name == "github":  # docs of math repos found by ghpoll (principia/ghdocs.py); text stays local
            from principia import ghdocs

            return list(ghdocs.records())
        if name == "parts":  # harness parts as stub records, from the local cache (principia/partstubs.py)
            from principia import partstubs

            return list(partstubs.records())
        if name == "fringe":  # metadata-only neighbours of the corpus (public via the snapshot) (principia/fringe.py, #260)
            from principia import fringe

            return list(fringe.records())
        if name == "library":  # papers we hold that no other source stands for (principia/libindex.py, #461); last, so it sees them
            from principia import libindex

            return list(libindex.records(self.db))
        if name == "missing":  # papers we lack, as stubs: yield to any record already carrying one of their ids
            from principia import missing

            def held(sch, v):
                return self.db.execute("SELECT 1 FROM idmap WHERE scheme=? AND value=? AND rid NOT LIKE 'missing:%' LIMIT 1",
                                       (sch, v)).fetchone() is not None
            return list(missing.records(held))
        from principia import litsrc
        recs = list(litsrc.get(name).records())
        if name == "oam":
            from principia import children, lit

            for r in list(recs):
                unit = os.path.join(lit.oam_dir(), r["id"].split(":", 1)[1])
                recs.extend(children.make(r, children.oam_pieces(unit)))
        return recs

    def keep_stale(self, name, error):
        """A source that failed or shrank keeps its last good rows; the marker (since, last_ok, error) lives in meta and
        feeds the build summary, the snapshot manifest and the escalation after STALE_LIMIT_DAYS."""
        row = self.db.execute("SELECT built, n FROM srcsig WHERE source=?", (name,)).fetchone()
        old = self.db.execute("SELECT v FROM meta WHERE k=?", ("stale:" + name,)).fetchone()
        since = json.loads(old[0])["since"] if old else time.strftime("%Y-%m-%d %H:%M")
        mark = dict(since=since, last_ok=row[0] if row else None, error=error[:300])
        self.db.execute("INSERT OR REPLACE INTO meta VALUES(?,?)", ("stale:" + name, json.dumps(mark)))
        self.db.commit()
        return dict(source=name, ok=False, stale=True, records=row[1] if row else 0, changed=False, error=error[:300])

    def clear_stale(self, name):
        self.db.execute("DELETE FROM meta WHERE k=?", ("stale:" + name,))

    def sync_source(self, name, force=False):
        t0 = time.time()
        if name == "work":
            return self.sync_work(force)
        if name == "notes":
            return self.sync_notes(force)
        try:
            recs = self.records_of(name)
        except Exception as e:  # noqa: BLE001  one source never sinks the build
            self.log(f"index: {name}: records() failed: {type(e).__name__}: {e}")
            return self.keep_stale(name, f"{type(e).__name__}: {e}")
        was = self.db.execute("SELECT n FROM srcsig WHERE source=?", (name,)).fetchone()
        if was and was[0] > 0 and name not in self.allow_shrink and len(recs) < VANISH_FRAC * was[0]:
            msg = f"shrank {was[0]} -> {len(recs)} records (kept the last good rows; --allow-failed {name} if intended)"
            self.log(f"index: {name}: {msg}")
            return self.keep_stale(name, msg)
        self.clear_stale(name)
        sig = _digest(recs) + ":" + self._extra_sig(name)
        old = self.db.execute("SELECT sig FROM srcsig WHERE source=?", (name,)).fetchone()
        nb = 0
        if force or not old or old[0] != sig:
            self.clear_source(name, recs)
            stmts = {}
            if name == "corpus":
                for r in recs:
                    if r["kind"] == "statement":
                        p = _parent(r)
                        stmts.setdefault(p, []).append(r["text"] or "")
            if name == "stacks":
                self.link_stacks(recs, stmts)
            for r in recs:
                st = "\n".join(stmts.get(r["id"], []))
                self.insert(r, st[:STMT_FTS_MAX] if name == "corpus" else st, st if name == "corpus" else "")
            if name == "corpus":
                nb = self.corpus_bodies(recs)
            if name == "github":
                nb = self.github_bodies(recs)
            self.db.execute("INSERT OR REPLACE INTO srcsig VALUES(?,?,?,?,?)",
                            (name, sig, len(recs), time.strftime("%Y-%m-%d %H:%M"), round(time.time() - t0, 1)))
            self.db.commit()
            changed = True
        else:
            if name == "corpus":
                nb = self.corpus_bodies(recs)
                self.db.commit()
            changed = False
        return dict(source=name, ok=True, records=len(recs), changed=changed, chunks=nb, seconds=round(time.time() - t0, 1))

    def github_bodies(self, recs):
        """The part of each repo doc past what its fts row holds, as body chunks; vanished files' chunks dropped."""
        want = {r["extra"]["doc_path"]: r["id"] for r in recs if r["kind"] == "work"}
        for (p,) in self.db.execute("SELECT path FROM files WHERE rid LIKE 'github:%'").fetchall():
            if p not in want:
                self.drop_body(p)
        n = 0
        for p, rid in want.items():
            self.drop_body(p)  # the record was just re-inserted: chunk again
            added = self.add_body(rid, p, TEXT_MAX)
            if added:
                self.db.execute("UPDATE records SET has_body=1 WHERE id=?", (rid,))
            n += added
        return n

    @staticmethod
    def link_stacks(recs, stmts):
        """Stacks tags and their Lean declarations index each other's words: a declaration carries its tag's name
        and statement (in its statements column, so "a point is the generic point iff its fibre is finite" finds
        eq_genericPoint_iff_finite_fibre), a tag carries its declarations' names as words (tags column, low weight).
        Index only: the GFDL statement is never copied into the declaration's stored text."""
        tags = {r["id"]: r for r in recs if r["kind"] == "statement"}
        names = {}
        for r in recs:
            if r["kind"] == "formal":
                tgt = next((l["target"] for l in r.get("links") or [] if l["rel"] == "formalizes"), None)
                t = tags.get(tgt)
                if t:
                    stmts.setdefault(r["id"], []).append(lean_words(t["title"].replace("-", " ")) + "\n" + (t["text"] or ""))
                    names.setdefault(tgt, []).append(lean_words((r.get("extra") or {}).get("lean_name") or r["title"]))
        for tid, ws in names.items():
            tags[tid]["_fts_tags"] = " ".join(ws)[:4000]

    # -- notes: incremental per cached page (size, mtime), like internal_prior's own index was
    def delete_ids(self, rids):
        """Delete records by id, with their statement children."""
        rids = list(rids)
        for i in range(0, len(rids), 500):
            part = rids[i:i + 500]
            qm = ",".join("?" * len(part))
            self.delete_where(f"id IN ({qm}) OR (parent IN ({qm}) AND {CHILD_SQL})", part + part)

    def sync_notes(self, force=False):
        from principia import internal_prior as ip
        t0 = time.time()
        cache = ip.cache_dir()
        if not Path(cache).is_dir():
            # no local notes cache (fresh clone): keep whatever notes the public snapshot provided
            return dict(source="notes", ok=True, records=0, changed=False, chunks=0, seconds=0.0,
                        skipped="no notes cache (./p notes scan)")
        sigs = ip.page_sigs(cache)
        old_sig = self.db.execute("SELECT sig FROM srcsig WHERE source='notes'").fetchone()
        if force or not old_sig or not old_sig[0].startswith(NOTES_SIG):
            self.delete_where("source=?", ("notes",))
            self.db.execute("DELETE FROM notepages")
            self.db.execute("DELETE FROM notepage_ids")
        old = {r[0]: (r[1], r[2]) for r in self.db.execute("SELECT page,size,mtime_ns FROM notepages")}
        ch = [n for n, v in sigs.items() if old.get(n) != v]
        gone = [n for n in old if n not in sigs]
        if not ch and not gone:
            n = self.db.execute("SELECT count(*) FROM records WHERE source='notes' AND kind!='statement'").fetchone()[0]
            self.db.execute("INSERT OR REPLACE INTO srcsig VALUES('notes',?,?,?,?)",
                            (f"{NOTES_SIG}:{len(sigs)}", n, time.strftime("%Y-%m-%d %H:%M"), 0.0))
            self.db.commit()
            return dict(source="notes", ok=True, records=n, changed=False, touched=0, seconds=round(time.time() - t0, 1))
        for name in ch + gone:
            self.delete_ids([r[0] for r in self.db.execute("SELECT rid FROM notepage_ids WHERE page=?", (name,))])
            self.db.execute("DELETE FROM notepage_ids WHERE page=?", (name,))
            self.db.execute("DELETE FROM notepages WHERE page=?", (name,))
        added, bodies = [], {}

        def offer(name):
            single = name.startswith(ip.SINGLE + "/")
            for rec in note_page_records(cache, name):
                prev = self.db.execute("SELECT page FROM notepage_ids WHERE rid=?", (rec["id"],)).fetchone()
                if prev:
                    if single or not prev[0].startswith(ip.SINGLE + "/"):
                        continue  # first copy wins; a full page replaces a fetched single note
                    self.delete_ids([rec["id"]])
                self.insert(rec)
                if not TEMPLATE_RE.match(rec["title"]):  # queue/task notes: already demoted, and no statements
                    from principia import children
                    for kid in children.make(rec, children.md_pieces(rec["_full"])):
                        self.insert(kid)
                self.db.execute("INSERT OR REPLACE INTO notepage_ids VALUES(?,?)", (rec["id"], name))
                added.append(rec["id"])
                bodies[rec["id"]] = (rec["title"], rec["_full"])
        for name in sorted(ch, key=lambda n: n.startswith(ip.SINGLE + "/")):
            offer(name)
            self.db.execute("INSERT OR REPLACE INTO notepages VALUES(?,?,?)", (name, *sigs[name]))
        for name in sigs:  # a removed or changed page may have shadowed a single note: re-offer them (dups skipped)
            if name.startswith(ip.SINGLE + "/") and name not in ch:
                offer(name)
                self.db.execute("INSERT OR REPLACE INTO notepages VALUES(?,?,?)", (name, *sigs[name]))
        self.note_key_terms(bodies)
        n = self.db.execute("SELECT count(*) FROM records WHERE source='notes' AND kind!='statement'").fetchone()[0]
        self.db.execute("INSERT OR REPLACE INTO srcsig VALUES('notes',?,?,?,?)",
                        (f"{NOTES_SIG}:{len(sigs)}", n, time.strftime("%Y-%m-%d %H:%M"), round(time.time() - t0, 1)))
        self.db.commit()
        return dict(source="notes", ok=True, records=n, changed=True, touched=len(added),
                    pages=len(ch), removed=len(gone), added=len(added), seconds=round(time.time() - t0, 1))

    def note_key_terms(self, bodies):
        """key_terms (a bag of rare terms, no body text) for freshly added notes, df from the fts vocabulary."""
        if not bodies:
            return
        n_docs = count_records(self.db)
        cache = {}

        def df(stem):
            if stem not in cache:
                r = self.db.execute("SELECT doc FROM fts_voc WHERE term=?", (stem,)).fetchone()
                cache[stem] = r[0] if r else 0
            return cache[stem]
        rows = []
        for rid, (title, body) in bodies.items():
            ex = json.loads(self.db.execute("SELECT extra FROM records WHERE id=?", (rid,)).fetchone()[0] or "{}")
            ex["key_terms"] = key_terms(title, body, df, n_docs)
            rows.append((json.dumps(ex, default=str), rid))
        self.db.executemany("UPDATE records SET extra=? WHERE id=?", rows)

    def _extra_sig(self, name):
        if name != "corpus":
            return SIGNALS_VERSION
        from principia import corpus
        out = []
        for n in ("papers.tsv", "triage.json"):  # triage decisions change signals/quality of unchanged records
            try:  # the content, not the mtime: every refresh rewrites both, which rebuilt the whole source each time (#553)
                out.append(hashlib.sha1(Path(corpus.corpus_file(n)).read_bytes()).hexdigest())
            except OSError:
                out.append("")
        return "|".join(out + [SIGNALS_VERSION, f"stmt{STMT_FTS_MAX}"])

    def corpus_bodies(self, recs):
        """Library text.txt (+ summary.md) of each corpus paper as body chunks; removed papers' chunks dropped."""
        from principia import corpus
        lib = Path(corpus.library_dir())
        want = {}
        for r in recs:
            lk = (r.get("extra") or {}).get("library_key")
            if r["kind"] == "work" and lk:
                for fn in ("text.txt", "summary.md"):
                    p = lib / lk / fn
                    if p.is_file():
                        want[str(p)] = r["id"]
        n = 0
        for p, rid in want.items():
            n += self.add_body(rid, p)
            self.db.execute("UPDATE records SET has_body=1 WHERE id=?", (rid,))
        for (p,) in self.db.execute("SELECT path FROM files WHERE rid LIKE 'corpus:%'").fetchall():
            if p not in want:
                self.drop_body(p)
        return n

    def sync_work(self, force=False):
        t0 = time.time()
        root = work_root()
        files = {str(p): p for p in work_files(root)}
        have = {r[0]: (r[1], r[2]) for r in self.db.execute("SELECT path, mtime_ns, size FROM files WHERE rid LIKE 'work:%'")}
        old_sig = self.db.execute("SELECT sig FROM srcsig WHERE source='work'").fetchone()
        force = force or not old_sig or not old_sig[0].endswith(WORK_SIG)
        snap = "from_snapshot" in {r[1] for r in self.db.execute("PRAGMA table_info(records)")}
        known = {r[0] for r in self.db.execute("SELECT id FROM records WHERE source='work' AND kind!='statement'" +
                                               (" AND from_snapshot=0" if snap else ""))}
        n_new = nb = 0
        cur_ids = set()
        for sp, p in files.items():
            rid = "work:" + os.path.relpath(sp, root)
            cur_ids.add(rid)
            try:
                st = os.stat(sp)
            except OSError:
                continue
            if not force and rid in known and have.get(sp) == (st.st_mtime_ns, st.st_size):
                continue
            rec = work_record(p, root)
            if rec is None:
                continue
            self.delete_ids([rid])
            self.drop_body(sp)
            self.insert(rec)
            self.work_children(rec, p)
            if rec["_body"]:
                nb += self.add_body(rid, sp, rec["_body"][1])
                self.db.execute("UPDATE records SET has_body=1 WHERE id=?", (rid,))
            else:  # remember the signature so an unchanged short memo is skipped next time
                self.db.execute("INSERT OR REPLACE INTO files VALUES(?,?,?,?)", (sp, st.st_mtime_ns, st.st_size, rid))
            n_new += 1
        gone = known - cur_ids
        self.delete_ids(gone)
        for (p,) in self.db.execute("SELECT path FROM files WHERE rid LIKE 'work:%'").fetchall():
            if p not in files:
                self.drop_body(p)
        self.db.execute("INSERT OR REPLACE INTO srcsig VALUES(?,?,?,?,?)",
                        ("work", f"files:{len(files)}:{WORK_SIG}", len(files), time.strftime("%Y-%m-%d %H:%M"), round(time.time() - t0, 1)))
        self.db.commit()
        return dict(source="work", ok=True, records=len(files), changed=bool(n_new or gone), updated=n_new,
                    removed=len(gone), chunks=nb, seconds=round(time.time() - t0, 1))

    def work_children(self, rec, path):
        from principia import children

        try:
            text = Path(path).read_text(encoding="utf-8", errors="replace")[:children.MAX_DOC]
        except OSError:
            return
        for kid in children.make(rec, children.file_pieces(str(path), text), lean=rec["subkind"] == "lean-file"):
            self.insert(kid)

    # -- dedupe
    def regroup(self):
        """grp = smallest record id of each same_as group of work records (strong ids); weak title+year fallback."""
        parent = {}

        def find(x):
            while parent.get(x, x) != x:
                parent[x] = parent.get(parent[x], parent[x])
                x = parent[x]
            return x

        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[max(ra, rb)] = min(ra, rb)
        work = {}
        strong = {}
        for rid, ids, title, src, yr, au in self.db.execute(
                "SELECT id, ids, title, source, year, authors FROM records WHERE kind='work'"):
            work[rid] = (title, src, yr, author_tokens(title, src, json.loads(au or "[]")))
            strong[rid] = idents.strong_ids(json.loads(ids or "{}"))
        # the strong-id grouping is the shared one (litkit/snapshot_db.py: also what the standalone SQLite build uses)
        parent.update(snapshot_db.group_strong(strong.items()))
        weak = set()
        bytitle = {}
        for rid, (title, src, yr, au) in work.items():
            t = norm_title(title_notice(paper_title({"title": title, "source": src}))[0])
            if len(t) >= SHORT_OK:
                bytitle.setdefault(t, []).append((rid, yr, au))
        for t, rows in bytitle.items():
            if len(rows) < 2 or len(rows) > 60:
                continue
            for i, (r1, y1, a1) in enumerate(rows):
                for r2, y2, a2 in rows[i + 1:]:
                    if find(r1) != find(r2) and weak_twin(t, y1, a1, y2, a2):
                        weak.update((r1, r2))
                        union(r1, r2)
        self.db.execute("UPDATE records SET grp=id, grp_weak=0")
        rows = [(find(r), int(r in weak), r) for r in work if find(r) != r or r in weak]
        self.db.executemany("UPDATE records SET grp=?, grp_weak=? WHERE id=?", rows)
        roots = {find(r) for r in work if find(r) != r}
        self.db.executemany("UPDATE records SET grp_weak=? WHERE id=?",
                            [(1, r) for r in weak if find(r) == r])
        self.db.commit()
        groups = {}
        for r in work:
            groups.setdefault(find(r), []).append(r)
        multi = [g for g in groups.values() if len(g) > 1]
        self.group_signals(multi)
        self.child_signals()
        return dict(groups=len(multi), records=sum(map(len, multi)), weak=len(weak), roots=len(roots))

    def group_signals(self, multi):
        """Signals belong to the work, not to the copy: within a same_as group (strong ids, or the title + year + first
        author fallback) a full-proof claim of any member flags them all (grp_claims), and a member without paper signals (a
        ccchallenge row, curated 0.55) takes the quality of the member that has them (grp_quality from the corpus
        paper). Recomputed from each member's own signals on every regroup, so nothing sticks when a group splits."""
        rows = {}
        for g in multi:
            for i in range(0, len(g), 500):
                part = g[i:i + 500]
                for r in self.db.execute(f"SELECT id, kind, trust, signals, grp_weak, source FROM records WHERE id IN "
                                         f"({','.join('?' * len(part))})", part):
                    rows[r[0]] = r
        stale = [r for r in self.db.execute("SELECT id, kind, trust, signals, grp_weak, source FROM records WHERE kind='work' "
                                            "AND signals LIKE '%\"grp%'") if r[0] not in rows]
        upd = []

        def own(r):
            s = {k: v for k, v in json.loads(r[3] or "{}").items() if not k.startswith("grp_")}
            s["red_flags"] = red_flags({"kind": r[1], "source": r[5]}, s)
            return s
        for r in stale:
            rid, kind, trust = r[:3]
            s = own(r)
            upd.append((json.dumps(s) if any(s.values()) else None, quality({"kind": kind, "trust": trust}, s), rid))
        for g in multi:
            mem = [(r[0], r[1], r[2], r[5], own(r)) for r in (rows.get(x) for x in g) if r]
            if len(mem) < 2:
                continue
            upd += [(json.dumps(s) if any(s.values()) else None, q, rid) for rid, s, q in group_member_signals(mem)]
        self.db.executemany("UPDATE records SET signals=?, quality=? WHERE id=?", upd)
        self.db.commit()
        return len(upd)

    def child_signals(self):
        """A corpus statement is read as part of its paper and stands for it in results (collapse by parent), so it
        takes the paper's quality and its full-proof claim (grp_claims) instead of a trust default."""
        upd = []
        for rid, sig, pq, psig in self.db.execute(
                "SELECT c.id, c.signals, p.quality, p.signals FROM records c JOIN records p ON p.id=c.parent "
                "WHERE c.source='corpus' AND c.kind='statement'"):
            s = {k: v for k, v in json.loads(sig or "{}").items() if not k.startswith("grp_")}
            ps = json.loads(psig or "{}")
            if ps.get("claims_full_proof") or ps.get("grp_claims"):
                s["grp_claims"] = True
            s["red_flags"] = list(ps.get("red_flags") or [])
            upd.append((json.dumps(s) if any(s.values()) else None, pq, rid))
        self.db.executemany("UPDATE records SET signals=?, quality=? WHERE id=?", upd)
        self.db.commit()
        return len(upd)

    def close(self):
        self.db.commit()
        self.db.close()


RESOLVE_SCHEMES = ("doi", "arxiv", "zenodo", "openalex")  # ids a mention can be matched to a work record by


def count_records(db):
    """Records that are not statement children of notes/oam/work: the corpus size that df and idf shares are taken
    against (the children are in cfts, not in the fts vocabulary)."""
    n = db.execute("SELECT count(*) FROM records").fetchone()[0]
    return max(n - db.execute(f"SELECT count(*) FROM records WHERE {CHILD_SQL}").fetchone()[0], 1)


def link_stats(db):
    """{rel: {total, resolved, external, dangling}}: a link target is resolved when it is a record id, dangling when
    it names a local source (`corpus:`, `notes:`, ...) but no such record exists, external otherwise (`doi:`, `arxiv:`,
    `oa:`, `principia:m-` ...). Dangling must stay 0 (tests/test_unified_links.py, build summary, export manifest)."""
    return count_links(db.execute("SELECT l.rel, l.dst, r.id IS NOT NULL FROM links l LEFT JOIN records r ON r.id=l.dst"))


def count_links(rows):
    """rows of (rel, dst, resolved) -> the link_stats() dict."""
    local = set(LOCAL_SOURCES + INTERNAL)
    out = {}
    for rel, dst, ok in rows:
        c = out.setdefault(rel, dict(total=0, resolved=0, external=0, dangling=0))
        c["total"] += 1
        c["resolved" if ok else "dangling" if dst.split(":", 1)[0] in local else "external"] += 1
    return dict(sorted(out.items()))


def finish_links(db, log=print):
    """Graph layers computed from the whole index, re-derived each build (idempotent):
    1. `principia:n-` targets (older rows, snapshot imports) -> the note record id;
    2. corpus `refs`: `corpus:A refs corpus:B` = paper A cites paper B (graph.tsv `from cites to`), both in the index;
    3. `mentions` of a doi/arxiv/zenodo/openalex id a work record carries -> a `mentions` edge to that record
       (the raw `mentions doi:...` edge stays). Only ids already in idmap; nothing is fetched.
    Returns the link_stats()."""
    db.execute("UPDATE links SET dst='notes:'||substr(dst,11) WHERE dst LIKE 'principia:n-%'")
    db.execute("UPDATE links SET dst='parts:'||substr(dst,11) WHERE dst LIKE 'principia:%-%' AND "
               "'parts:'||substr(dst,11) IN (SELECT id FROM records WHERE source='parts')")
    # a part names a note the index never fetched: an external id, not a dangling local one
    db.execute("UPDATE links SET dst='principia:'||substr(dst,7) WHERE src LIKE 'parts:%' AND dst LIKE 'notes:%' AND "
               "dst NOT IN (SELECT id FROM records WHERE source='notes')")
    gp = None
    try:
        from principia import corpus
        gp = corpus.corpus_file("graph.tsv")
    except Exception:  # noqa: BLE001
        pass
    if gp is not None and Path(gp).is_file():
        have = {r[0] for r in db.execute("SELECT id FROM records WHERE source='corpus'")}
        edges = set()
        with open(gp, encoding="utf-8") as f:
            next(f, None)
            for line in f:
                c = line.rstrip("\n").split("\t")
                if len(c) >= 2 and (len(c) < 3 or c[2] == "cites"):
                    a, b = "corpus:" + c[0], "corpus:" + c[1]
                    if a in have and b in have and a != b:
                        edges.add((a, "refs", b))
        db.execute("DELETE FROM links WHERE rel='refs' AND src LIKE 'corpus:%'")
        db.executemany("INSERT INTO links VALUES(?,?,?)", sorted(edges))
    db.execute("DELETE FROM links WHERE rel='refs' AND dst LIKE 'missing:%'")
    try:
        from principia import missing
        have_m = {r[0] for r in db.execute("SELECT id FROM records WHERE source='missing'")}
        have_c = {r[0] for r in db.execute("SELECT id FROM records WHERE source='corpus'")}
        db.executemany("INSERT INTO links VALUES(?,'refs',?)",
                       sorted({(a, b) for a, b in missing.edges() if a in have_c and b in have_m}))
    except Exception:  # noqa: BLE001  no stub cache: nothing to add
        pass
    db.execute("DELETE FROM links WHERE rel='mentions' AND dst IN (SELECT id FROM records WHERE kind='work')")
    for sch in RESOLVE_SCHEMES:
        db.execute("INSERT INTO links SELECT DISTINCT l.src,'mentions',m.rid FROM idmap m JOIN links l ON l.dst=? || m.value "
                   "JOIN records r ON r.id=m.rid AND r.kind='work' WHERE m.scheme=? AND l.rel='mentions' AND l.src<>m.rid",
                   (sch + ":", sch))
    st = link_stats(db)
    db.execute("INSERT OR REPLACE INTO meta VALUES('link_stats',?)", (json.dumps(st),))
    db.commit()
    return st


VANISH_FRAC = 0.5  # a synced source that keeps under this share of its previous records is stale, not replaced (the
#                    publish guard only objects above 10% and 50 records, so small sources need this one)
STALE_LIMIT_DAYS = 3.0  # a source stale longer than this is a real failure
PARTIAL_RC = 5  # `--build` exit code: finished, but some source is stale (chores: partial); 1 = a real failure


def stale_report(db, synced, now=None, limit_days=STALE_LIMIT_DAYS):
    """[{source, since, last_ok, error, days, expired}] for the synced sources that are stale in the index."""
    now = now or time.time()
    out = []
    for k, v in db.execute("SELECT k, v FROM meta WHERE k LIKE 'stale:%'"):
        name = k.split(":", 1)[1]
        if name not in synced:
            continue
        m = json.loads(v)
        try:
            days = (now - time.mktime(time.strptime(m["since"], "%Y-%m-%d %H:%M"))) / 86400
        except (ValueError, KeyError):
            days = 0.0
        out.append(dict(source=name, **m, days=round(days, 2), expired=days > limit_days))
    return sorted(out, key=lambda r: r["source"])


def stale_sources(path):
    """{source: {since, last_ok, error}} as recorded in the index at `path` (for the snapshot manifest)."""
    try:
        db = sqlite3.connect(f"file:{path}?mode=ro", uri=True)
        try:
            return {k.split(":", 1)[1]: json.loads(v) for k, v in db.execute("SELECT k, v FROM meta WHERE k LIKE 'stale:%'")}
        finally:
            db.close()
    except sqlite3.Error:
        return {}


def build(path=None, only=None, force=False, log=print, allow=()):
    """Refresh the unified index (incremental per source / per file). Returns a summary dict."""
    import fcntl
    t0 = time.time()
    path = Path(path or db_path())
    os.makedirs(path.parent, exist_ok=True)
    with open(str(path) + ".lock", "a") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        b = Builder(path, log)
        res = []
        b.allow_shrink = set(allow or ())
        with parsememo.active(str(path) + ".memo", prune=not only):  # parsed statements of unchanged docs (#553)
            for name in (only or (LOCAL_SOURCES + INTERNAL)):
                r = b.sync_source(name, force)
                res.append(r)
                if r.get("changed") or r.get("chunks"):
                    log(f"index: {name}: {r['records']} records" + (f", {r['chunks']} chunks" if r.get("chunks") else "")
                        + f" ({r.get('seconds', 0)}s)")
        light = bool(only) and all(x == "notes" for x in only)  # a notes refresh: no regroup, optimize only if big
        dd = dict(groups=0, records=0, weak=0, roots=0) if light else b.regroup()
        b.db.execute("INSERT OR REPLACE INTO meta VALUES('built',?)", (time.strftime("%Y-%m-%d %H:%M:%S"),))
        lk = finish_links(b.db, log)
        if any((r.get("changed") and (not light or r.get("touched", 0) > 2000)) or r.get("chunks") for r in res):
            b.db.execute("INSERT INTO fts(fts) VALUES('optimize')")
            b.db.execute("INSERT INTO cfts(cfts) VALUES('optimize')")
            b.db.execute("INSERT INTO body(body) VALUES('optimize')")
            if b.parts:
                from principia import unified_parts
                unified_parts.optimize(b.db)
        b.close()
    db = sqlite3.connect(str(path))
    db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    db.close()
    out = dict(sources=res, dedupe=dd, links=lk, seconds=round(time.time() - t0, 1), path=str(path),
               mb=round(path.stat().st_size / 1e6, 1))
    _db = sqlite3.connect(str(path))
    out["stale"] = stale_report(_db, {r["source"] for r in res})
    _db.close()
    out["warnings"] = list(b.warnings)
    log(f"index: {path}: {out['mb']} MB, {out['seconds']}s; same_as groups {dd['groups']} ({dd['records']} records, "
        f"{dd['weak']} by title+year only)")
    log("index: links " + ", ".join(f"{k} {v['total']}" + (f" ({v['dangling']} dangling)" if v["dangling"] else "") for k, v in lk.items()))
    return out


def notes_stale(path=None, cache=None):
    """True when the notes pages in the cache differ from what the index last ingested (one cheap stat pass)."""
    from principia import internal_prior as ip
    cache = Path(cache or ip.cache_dir())
    sigs = ip.page_sigs(cache) if cache.is_dir() else {}
    db = sqlite3.connect(f"file:{path or db_path()}?mode=ro", uri=True)
    try:
        sg = db.execute("SELECT sig FROM srcsig WHERE source='notes'").fetchone()
        if not sg or not sg[0].startswith(NOTES_SIG):
            return True
        return {r[0]: (r[1], r[2]) for r in db.execute("SELECT page,size,mtime_ns FROM notepages")} != sigs
    except sqlite3.Error:
        return True
    finally:
        db.close()


def stats(path=None):
    db = sqlite3.connect(f"file:{path or db_path()}?mode=ro", uri=True)
    try:
        by = [dict(source=s, kind=k, subkind=sk, n=n) for s, k, sk, n in db.execute(
            "SELECT source, kind, subkind, count(*) FROM records GROUP BY 1,2,3 ORDER BY 1,2,3")]
        tot = db.execute("SELECT count(*) FROM records").fetchone()[0]
        ch = db.execute("SELECT count(*) FROM chunks").fetchone()[0]
        grp = db.execute("SELECT count(*), sum(c) FROM (SELECT grp, count(*) c FROM records WHERE kind='work' GROUP BY grp "
                         "HAVING c>1)").fetchone()
        weak = db.execute("SELECT count(*) FROM records WHERE grp_weak=1").fetchone()[0]
        srcs = [dict(source=s, n=n, built=b, seconds=sec) for s, n, b, sec in db.execute("SELECT source,n,built,seconds FROM srcsig")]
        built = (db.execute("SELECT v FROM meta WHERE k='built'").fetchone() or [None])[0]
        flags = db.execute("SELECT count(*) FROM records WHERE signals LIKE '%red_flags\": [\"%'").fetchone()[0]
    finally:
        db.close()
    return dict(records=tot, chunks=ch, by=by, same_as_groups=grp[0], same_as_records=grp[1] or 0, weak=weak,
                sources=srcs, built=built, flagged=flags, mb=round(os.path.getsize(path or db_path()) / 1e6, 1))


# ---------------------------------------------------------------------- search
def _csv(v):
    if not v:
        return []
    if isinstance(v, (list, tuple)):
        return [x for x in v if x]
    return [x.strip() for x in str(v).split(",") if x.strip()]


ROWSETS_MAX = 8  # temp tables one Index keeps (Index.rowset); the sweep's steady filter sets are 3
ROWS_MAX = 60000  # record rows one Index keeps in the prior route (_search); a sweep's candidates are mostly the same papers


class Index:
    """Read side. search() -> [dict(rec fields..., score, text_score, snippet, snippet_label, also)]."""

    def __init__(self, path=None):
        self.path = str(path or db_path())
        self.db = sqlite3.connect(f"file:{self.path}?mode=ro", uri=True)
        # temp tables (rowset) and sorter b-trees in memory, not in temp files: 20% off a claim search's body query. Set
        # before any temp object exists (changing it later drops them); the index file stays read-only.
        self.db.execute("PRAGMA temp_store=MEMORY")
        self.db.row_factory = sqlite3.Row
        self.works = None  # works.Membership; set to override, else read from the ledger on first use

    def membership(self):
        """rid -> work from the works ledger (work/lit/works.tsv). Only the registered index uses it: another index
        (a test's, a snapshot) has its own ids and falls back to the build-time grp."""
        if self.works is None:
            from principia import works
            try:
                same = Path(self.path).resolve() == Path(paths.data_path("unified_db", quiet=True)).resolve()
            except OSError:
                same = False
            self.works = works.membership() if same else works.Membership()
        return self.works

    def work_key(self, rid, grp=None):
        """The collapse key of a record: its work, else the build-time same_as group, else itself."""
        m = self.membership()
        w = m.work_of(rid)
        if w or not grp or not m:
            return w or grp or rid
        # a record newer than the ledger: it joins the work its same_as group-mates are in, else keeps the group
        c = self.__dict__.setdefault("_grp_work", {})
        if grp not in c:
            c[grp] = next((x for (x,) in self.db.execute("SELECT id FROM records WHERE grp=?", (grp,)) if m.work_of(x)), None)
            c[grp] = m.work_of(c[grp]) if c[grp] else grp
        return c[grp]

    def close(self):
        self.db.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def __del__(self):  # a forgotten Index must not leak its read-only connection (ResourceWarning)
        try:
            self.db.close()
        except Exception:  # noqa: BLE001
            pass

    def filters_sql(self, f):
        where, args = [], []
        for col, key in (("kind", "kind"), ("subkind", "type"), ("source", "source"), ("status", "status")):
            vals = _csv(f.get(key))
            if vals:
                where.append(f"r.{col} IN ({','.join('?' * len(vals))})")
                args += vals
        if "parts" not in _csv(f.get("source")) and not any(t.startswith("part") for t in _csv(f.get("type"))):
            where.append("r.source <> 'parts'")  # part stubs are graph nodes, not search results, unless asked for
        if "missing" not in _csv(f.get("source")):
            where.append("r.source <> 'missing'")  # so are the stubs of papers we lack
        from principia import fringe  # the tier is defined there: a fringe record is one of its source
        for key, neg in (("tier", False), ("not_tier", True)):
            for t in _csv(f.get(key)):
                if t not in fringe.TIERS:
                    continue
                where.append("r.source " + ("=" if (t == fringe.FRINGE) != neg else "<>") + " ?")
                args.append(fringe.SOURCE)
        tr = _csv(f.get("trust"))
        if tr:
            where.append("(" + " OR ".join("r.trust LIKE ?" for _ in tr) + ")")
            args += [t + "%" for t in tr]
        if f.get("min_quality") is not None:
            where.append("r.quality >= ?")
            args.append(float(f["min_quality"]))
        if f.get("no_offsense"):
            where.append("r.signals NOT LIKE '%\"off_sense\"%'")
        if f.get("public"):
            where.append("r.local_only = 0")
        for au in _csv(f.get("not_author")):  # records none of whose authors is this one
            where.append("NOT EXISTS (SELECT 1 FROM json_each(r.authors) WHERE value=?)")
            args.append(au)
        if f.get("years"):  # (lo, hi) publication years, either end open; undated records (Lean files, ...) are excluded
            lo, hi = f["years"]
            where.append("CAST(substr(r.date,1,4) AS INTEGER) BETWEEN ? AND ?")
            args += [lo if lo is not None else 0, hi if hi is not None else 9999]
        if f.get("before"):  # strict upper bound on the date (notes carry minutes: extra.dt)
            where.append("COALESCE(json_extract(r.extra,'$.dt'), r.date) < ?")
            args.append(str(f["before"]))
        # search operators (principia/qparse.py): "phrase" required, -word excluded, title:x, author:x
        # +r.rowid: without it SQLite may probe the id index once per FTS match for every row (seconds)
        for key, neg in (("phrases", ""), ("exclude", "NOT ")):
            for ph in f.get(key) or []:
                e = _phrase(ph)
                if e:
                    inx = " OR ".join(f"+r.rowid IN (SELECT rowid FROM {t} WHERE {t} MATCH ?)" for t in self.tables())
                    where.append(f"{neg}({inx} OR r.id IN "
                                 "(SELECT c.rid FROM body JOIN chunks c ON c.rowid=body.rowid WHERE body MATCH ?))")
                    args += [e] * (len(self.tables()) + 1)
        for ph in f.get("title_has") or []:
            e = _phrase(ph)
            if e:
                inx = " OR ".join(f"+r.rowid IN (SELECT rowid FROM {t} WHERE {t} MATCH ?)" for t in self.tables())
                where.append(f"({inx})")
                args += ["title : " + e] * len(self.tables())
        for au in f.get("author_has") or []:
            where.append("r.authors LIKE ? ESCAPE '\\'")
            args.append("%" + re.sub(r"([%_\\])", r"\\\1", au.strip()) + "%")
        return where, args

    def vocab_df(self, stems):
        """{fts stem: document frequency} over every record (the fts vocabulary)."""
        out = {}
        for t in stems:
            r = self.db.execute("SELECT doc FROM fts_voc WHERE term=?", (t,)).fetchone()
            out[t] = r[0] if r else 0
        return out

    def term_df(self, term):
        """Document frequency of one query term over all records (fts vocabulary, folded and stemmed as indexed; a term
        the tokenizer splits counts as its rarest part, the AND of them). Cached per index object."""
        memo = self.__dict__.setdefault("_tdf", {})
        if term not in memo:
            parts = re.findall(r"[^\W_]+", term) or [term]
            st = stem_words(parts)
            try:
                dfs = self.vocab_df([st.get(x, x) for x in parts])
                memo[term] = min(dfs.values())
            except sqlite3.Error:
                memo[term] = 0
        return memo[term]

    def prune_common(self, terms):
        """terms without those in more than DF_MAX of all records, keeping at least the DF_KEEP rarest (order kept)."""
        if len(terms) <= DF_KEEP:
            return terms
        n = self.__dict__.get("_nrec")
        if n is None:
            try:
                n = self._nrec = count_records(self.db)
            except sqlite3.Error:
                return terms
        df = {t: self.term_df(t) for t in terms}
        keep = {t for t in terms if df[t] <= DF_MAX * n}
        if len(keep) < DF_KEEP:
            keep = set(sorted(terms, key=lambda t: (df[t], terms.index(t)))[:DF_KEEP])
        return [t for t in terms if t in keep]

    def note_df(self, term):
        """Number of notes holding one (folded) term."""
        # CROSS JOIN (here and below) keeps fts the outer loop; some SQLite versions else walk rec_src and MATCH per row
        memo = self.__dict__.setdefault("_ndf", {})  # a sweep asks for the same common words for every note
        if term not in memo:
            try:
                memo[term] = self.db.execute("SELECT count(*) FROM fts CROSS JOIN records r ON r.rowid=fts.rowid WHERE fts MATCH ? AND "
                                             "r.source='notes'", ('"' + term.replace('"', " ") + '"',)).fetchone()[0]
            except sqlite3.Error:
                return 0
        return memo[term]

    def note_rows(self, expr, f, limit, weights=(W_TITLE, W_TEXT, 0.0, 0.0)):
        """Notes matching an FTS expression under the usual filters (not_author, before...): rows of
        (id, author, dt, title, channel, page, consts, bm25 score), best first. For ./p prior (internal_prior)."""
        f = dict(f, kind="internal", type="note")
        where, args = self.filters_sql(f)
        sql = ("SELECT r.id, json_extract(r.authors,'$[0]'), json_extract(r.extra,'$.dt'), r.title, json_extract(r.extra,'$.channel'), "
               "json_extract(r.extra,'$.page'), json_extract(r.extra,'$.consts'), -bm25(fts,?,?,?,?) FROM fts "
               "CROSS JOIN records r ON r.rowid=fts.rowid WHERE fts MATCH ?" + "".join(" AND " + w for w in where) +
               " ORDER BY bm25(fts,?,?,?,?) LIMIT ?")
        return self.db.execute(sql, (*weights, expr, *args, *weights, limit)).fetchall()

    def note_by_id(self, nid):
        r = self.db.execute("SELECT r.id, json_extract(r.authors,'$[0]'), json_extract(r.extra,'$.dt'), r.title, "
                            "json_extract(r.extra,'$.channel'), json_extract(r.extra,'$.page') FROM records r "
                            "WHERE r.id=? AND r.source='notes'", ("notes:" + nid,)).fetchone()
        return tuple(r) if r else None

    def lookup(self, scheme, value, limit=20, mentions=True):
        """Records holding this id, then (mentions=True) records linking to it (mentions/same_as)."""
        rows = list(self.db.execute("SELECT r.* FROM idmap m JOIN records r ON r.id=m.rid WHERE m.scheme=? AND m.value=? "
                                    "LIMIT ?", (scheme, value, limit)))
        if scheme == "lean" and not rows:
            rows = list(self.db.execute("SELECT r.* FROM idmap m JOIN records r ON r.id=m.rid WHERE m.scheme='lean' AND "
                                        "m.value LIKE ? LIMIT ?", ("%." + value, limit)))
        # other ids of the same work (Zenodo version DOI, Hexagon id, ...): work/lit/id-aliases.tsv (#485)
        for key in id_aliases.keys_for(scheme, value, direct=bool(rows)):
            found = self.db.execute("SELECT * FROM records WHERE id=?", ("corpus:" + key,)).fetchone()
            if found is not None and all(r["id"] != found["id"] for r in rows):
                rows.append(found)
        pre = {"openalex": "oa"}.get(scheme, scheme)
        refs = [] if not mentions else list(self.db.execute("SELECT r.*, l.rel AS rel FROM links l JOIN records r ON r.id=l.src WHERE l.dst IN (?,?) "
                                    "LIMIT ?", (f"{scheme}:{value}", f"{pre}:{value}", limit)))
        have = {r["id"] for r in rows}
        # the record that holds the id, best first (a refereed paper before its ccc card), same_as twins joined into it
        rows.sort(key=lambda r: (-TRUST_Q.get((r["trust"] or "").split(" ")[0], 0.5), -(r["quality"] or 0.0),
                                 r["source"] == "ccc", r["id"]))
        out, by_work = [], {}
        for r in rows:
            h = self.hit(r, 0.0, "id", f"{scheme}:{value}")
            key = self.work_key(r["id"], r["grp"]) if r["kind"] == "work" else None
            first = by_work.get(key) if key else None
            if first is not None:
                self.join_copy(first, r)
                continue
            if key:
                by_work[key] = h
            out.append(h)
        return out + [self.hit(r, 0.0, r["rel"], f"{scheme}:{value}") for r in refs if r["id"] not in have]

    def tables(self):
        """The fts tables to search: `fts`, and `cfts` (statement children) when the index holds it."""
        t = self.__dict__.get("_tables")
        if t is None:
            has = self.db.execute("SELECT 1 FROM sqlite_master WHERE name='cfts'").fetchone()
            t = self._tables = ("fts", "cfts") if has else ("fts",)
        return t

    def rowsets_on(self):
        """Use rowset() temp tables for the filters: in the prior route only (claim sentences of a sweep, many searches
        with the same few filter sets on one reused Index; corpus._shared_index). One-off searches keep the direct join."""
        from principia import unified_parts
        return "prior" in unified_parts._ROUTE

    def rowset(self, where, args, chunks=False):
        """A temp table of what a filter set admits, built once per Index object (= connection) and filter set: the
        record rowids (`rowid`), or with chunks=True the body chunks of those records (`rowid` = chunk rowid, `rid` =
        record rowid, path, start, len). Joining an fts table to it instead of to `records` gives the same rows and
        scores (the filter is the same WHERE over the same records, fts stays the outer loop, so ORDER BY ... LIMIT
        ties come out in the same order) but skips a records-row lookup per fts match: 4-5x faster on claim
        sentences whose common words match 50-100k records. The temp schema is per connection; the index file is
        never written."""
        memo = self.__dict__.setdefault("_rowsets", {})
        key = (tuple(where), tuple(args), chunks)
        name = memo.pop(key, None)
        if name is None:
            if len(memo) >= ROWSETS_MAX:  # a query's own "phrase" filters make one-off sets: drop the least recently used
                self.db.execute(f"DROP TABLE temp.{memo.pop(next(iter(memo)))}")
            n = self.__dict__.get("_rowset_n", 0)
            self._rowset_n = n + 1
            name = f"rowset{n}"
            cond = " AND ".join(where) or "1"
            if chunks:
                self.db.execute(f"CREATE TEMP TABLE {name}(rowid INTEGER PRIMARY KEY, rid INTEGER, path TEXT, start INTEGER, "
                                "len INTEGER)")
                self.db.execute(f"INSERT INTO temp.{name} SELECT c.rowid, r.rowid, c.path, c.start, c.len FROM chunks c "
                                f"JOIN records r ON r.id=c.rid WHERE {cond}", args)
            else:
                self.db.execute(f"CREATE TEMP TABLE {name}(rowid INTEGER PRIMARY KEY)")
                self.db.execute(f"INSERT INTO temp.{name} SELECT r.rowid FROM records r WHERE {cond}", args)
        memo[key] = name  # (re)inserted last: the dict's order is the use order
        return "temp." + name

    def _match_from(self, table, where, args):
        """(FROM ... WHERE clause text, args) joining fts `table` to the records a filter set admits, its MATCH ? first:
        via rowset() when rowsets_on(), else a CROSS JOIN to records with the filters inline. Rows are `table`.rowid."""
        if self.rowsets_on():
            return f"{table} CROSS JOIN {self.rowset(where, args)} x ON x.rowid={table}.rowid WHERE {table} MATCH ?", []
        return (f"{table} CROSS JOIN records r ON r.rowid={table}.rowid WHERE {table} MATCH ?" +
                "".join(" AND " + w for w in where)), list(args)

    def rec_scores(self, terms, f, limit, hq=False):
        out = self.parent_scores(terms, f, limit, hq)
        if not hq and "cfts" in self.tables():  # children are works' parts, never in the high-quality paper pool
            for r, s in self.rec_scores_plain(terms, f, limit, table="cfts").items():
                out[r] = s * CHILD_W
        return out

    def parent_scores(self, terms, f, limit, hq=False):
        """Keyword scores of every record that is not a statement child."""
        from principia import unified_parts
        if unified_parts.active(self):  # PRINCIPIA_INDEX=v2: per-population, per-field statistics
            a, nt = unified_parts.BLEND, getattr(self, "_qnum", ())
            if not a:
                return unified_parts.rec_scores(self, terms, f, limit, hq, nt)
            out = unified_parts.blend(unified_parts.rec_scores(self, terms, f, limit, hq),
                                      self.rec_scores_plain(terms, f, limit, hq), a)
            for r, s in unified_parts.num_scores(self, nt, f, limit, hq).items():  # numbers count in full, not diluted
                out[r] = out.get(r, 0.0) + s
            return out
        return self.rec_scores_plain(terms, f, limit, hq)

    def rec_scores_plain(self, terms, f, limit, hq=False, table="fts"):
        expr = match_expr(terms)
        where, args = self.filters_sql(f)
        if hq:
            where.append(HQ_SQL)
        frm, fargs = self._match_from(table, where, args)
        sql = f"SELECT {table}.rowid AS rowid, -bm25({table},?,?,?,?) AS s FROM {frm} ORDER BY bm25({table},?,?,?,?) LIMIT ?"
        w = (W_TITLE, W_TEXT, W_STMT, W_TAGS)
        return {row[0]: row[1] for row in self.db.execute(sql, (*w, expr, *fargs, *w, limit))}

    def fts_and_hq_scores(self, terms, f, limit, hq_limit):
        """(rec_scores_plain(terms, f, limit), rec_scores_plain(terms, f, hq_limit, hq=True)) from one fts MATCH: the
        matches are materialized once (in fts order) and both ORDER BY ... LIMITs read them, so each pool gets the same
        rows, scores and tie order as its own query. Needs rowsets_on() (the two filter sets are rowset tables)."""
        expr = match_expr(terms)
        where, args = self.filters_sql(f)
        rs, rs_hq = self.rowset(where, args), self.rowset(where + [HQ_SQL], args)
        w = (W_TITLE, W_TEXT, W_STMT, W_TAGS)
        sql = (f"WITH m AS MATERIALIZED (SELECT fts.rowid AS rowid, bm25(fts,?,?,?,?) AS b FROM fts CROSS JOIN {rs} x "
               "ON x.rowid=fts.rowid WHERE fts MATCH ?) "
               "SELECT * FROM (SELECT 0, rowid, -b FROM m ORDER BY b LIMIT ?) UNION ALL "
               f"SELECT * FROM (SELECT 1, m.rowid, -b FROM m CROSS JOIN {rs_hq} h ON h.rowid=m.rowid ORDER BY b LIMIT ?)")
        main, hq = {}, {}
        for pool, rowid, s in self.db.execute(sql, (*w, expr, limit, hq_limit)):
            (hq if pool else main)[rowid] = s
        return main, hq

    def name_terms(self, terms):
        """Query terms that name a record: a word (5+ letters) that at most NAME_DF paper titles hold, 'bruckman' in
        "Bruckman retracted proof of the Collatz conjecture". Needs the partitioned index (its title vocabulary); () without."""
        from principia import unified_parts
        if not NAME_DF or not unified_parts.active(self):
            return ()
        out = []
        for t in terms:
            if len(t) < 5 or not t.isalpha():
                continue
            n = self.db.execute("SELECT count(*) FROM pt_paper_title WHERE pt_paper_title MATCH ?", (_term(t),)).fetchone()[0]
            if 0 < n <= NAME_DF:
                out.append(t)
        return tuple(out)

    def all_term_rows(self, terms, f):
        """Rowids holding every term (under filters), for the COORD bonus."""
        where, args = self.filters_sql(f)
        expr = " AND ".join(_phrase(t) for t in terms if _phrase(t))
        out = set()
        for t in self.tables() if expr else ():
            frm, fargs = self._match_from(t, where, args)
            out.update(r[0] for r in self.db.execute(f"SELECT {t}.rowid FROM {frm}", (expr, *fargs)))
        return out

    def title_run_rows(self, q, terms, f):
        """Rowids whose title holds one of title_runs(q, terms), for the TITLE_RUN bonus."""
        expr = " OR ".join("title : " + p for p in title_runs(q, terms))
        where, args = self.filters_sql(f)
        out = set()
        for t in self.tables() if expr else ():
            frm, fargs = self._match_from(t, where, args)
            out.update(row[0] for row in self.db.execute(f"SELECT {t}.rowid FROM {frm} LIMIT 500", (expr, *fargs)))
        return out

    def phrase_rows(self, terms, f):
        if len(terms) < 2:
            return set()
        where, args = self.filters_sql(f)
        out = set()
        for t in self.tables():
            frm, fargs = self._match_from(t, where, args)
            out.update(row[0] for row in self.db.execute(f"SELECT {t}.rowid FROM {frm} LIMIT 500", (match_expr(terms, True), *fargs)))
        return out

    def body_scores(self, terms, f, limit):
        expr = match_expr(terms)
        where, args = self.filters_sql(f)
        if self.rowsets_on():  # the chunks of the admitted records in one temp table (rowset): no chunks or records lookup
            sql = (f"SELECT c.rid, -bm25(body) AS s, c.path, c.start, c.len FROM body CROSS JOIN {self.rowset(where, args, chunks=True)} c "
                   "ON c.rowid=body.rowid WHERE body MATCH ? ORDER BY bm25(body) LIMIT ?")
            where, args = [], []
        else:
            sql = ("SELECT r.rowid, -bm25(body) AS s, c.path, c.start, c.len FROM body JOIN chunks c ON c.rowid=body.rowid "
                   "JOIN records r ON r.id=c.rid WHERE body MATCH ?" + "".join(" AND " + w for w in where) +
                   " ORDER BY bm25(body) LIMIT ?")
        out = {}
        for rowid, s, p, a, ln in self.db.execute(sql, (expr, *args, limit)):
            if rowid not in out:
                out[rowid] = (s, (p, a, ln))
        return out

    def idf(self, term):
        """Approximate idf from the fts vocabulary is not stored (contentless); rank by df over a MATCH count. Cached per
        index object."""
        memo = self.__dict__.setdefault("_idf", {})
        if term not in memo:
            try:
                memo[term] = self.db.execute("SELECT count(*) FROM fts WHERE fts MATCH ?", (match_expr([term]),)).fetchone()[0]
            except sqlite3.Error:
                memo[term] = 0
        return memo[term]

    def decimal_rows(self, q, f):
        """{rowid: bonus} for records holding a decimal of the query (0.84 -> the phrase "0 84"; the tokenizer splits on
        the point, so the two halves alone match every "0" and every "84")."""
        from principia import numtok
        decs = list(dict.fromkeys(re.findall(r"(?<![\w.])\d+\.\d+(?![\w.])", numtok.comma_decimals(textfold.canon(q or "")))))[:4]
        from principia import unified_parts
        if not DEC_BONUS or not decs or unified_parts.active(self):  # v2 has the numeric-token field instead
            return {}
        where, args = self.filters_sql(f)
        out = {}
        for d in decs:
            a, b = d.split(".")
            frm, fargs = self._match_from("fts", where, args)
            for (rowid,) in self.db.execute(f"SELECT fts.rowid FROM {frm} LIMIT 300", (f'"{a} {b}"', *fargs)):
                out[rowid] = out.get(rowid, 0.0) + DEC_BONUS
        return out

    def search(self, q, n=10, filters=None, collapse=True, pool=300, qw=None):
        from principia import numtok, qparse, unified_parts
        q, filters = qparse.split(q, filters)
        self._qnum = numtok.tokens(q) if unified_parts.active(self) else ()
        try:
            return self._search(q, n, filters, collapse, pool, qw)
        finally:
            self._qnum = ()

    def _search(self, q, n=10, filters=None, collapse=True, pool=300, qw=None):
        f = dict(filters or {})
        terms = terms_of(q)[:MAXTERMS]
        if not terms:
            return []
        mterms = terms_of(q, joined=True)[:MAXTERMS + 2]
        qw = QW if qw is None else qw
        try:
            from principia import unified_parts
            if "prior" in unified_parts._ROUTE:  # long claim sentences only; plain searches lost eval rows when pruned
                mterms = self.prune_common(mterms)
            if HQ_K and self.rowsets_on() and not unified_parts.active(self):  # both pools from one fts MATCH
                rec, hqs = self.fts_and_hq_scores(mterms, f, pool, int(HQ_K))
                if "cfts" in self.tables():  # as rec_scores
                    for r, s in self.rec_scores_plain(mterms, f, pool, table="cfts").items():
                        rec[r] = s * CHILD_W
            else:
                rec = self.rec_scores(mterms, f, pool)
                hqs = self.rec_scores(mterms, f, int(HQ_K), hq=True) if HQ_K else {}
            for k, v in hqs.items():  # strong papers that rank low on keywords alone still reach the reranker
                rec.setdefault(k, v)
            rare = sorted(mterms, key=self.idf)[:BODYTERMS] if len(mterms) > BODYTERMS else mterms
            body = self.body_scores(rare, f, pool * 3)
            phr = self.phrase_rows(terms, f)
            dec = self.decimal_rows(q, f)
        except sqlite3.OperationalError:
            return []
        scored = []
        for rowid in set(rec) | set(body):
            s = rec.get(rowid, 0.0)
            b = body[rowid][0] if rowid in body else 0.0
            ts = s + W_BODY * b / (1 + b / BODY_CAP)
            if rowid in phr:
                ts += 0.5 * s + 2
            ts += dec.get(rowid, 0.0)
            scored.append((ts, rowid))
        if not scored:
            return []
        qrows = {}
        ids = [r for _, r in scored]
        memo = self.__dict__.setdefault("_rows", {}) if self.rowsets_on() else None  # a sweep meets the same papers again
        if memo is not None:
            qrows = {r: memo[r] for r in ids if r in memo}
            ids = [r for r in ids if r not in qrows]
            if len(memo) + len(ids) > ROWS_MAX:
                memo.clear()
        for i in range(0, len(ids), 900):
            part = ids[i:i + 900]
            for row in self.db.execute(f"SELECT * FROM records WHERE rowid IN ({','.join('?' * len(part))})", part):
                qrows[row["rowid"]] = row
                if memo is not None:
                    memo[row["rowid"]] = row
        full = self.all_term_rows(terms, f) if COORD and len(terms) >= COORD_TERMS else set()
        scored = [(ts * (1 + COORD) if rowid in full else ts, rowid) for ts, rowid in scored]
        titled = self.title_run_rows(q, terms, f) if TITLE_RUN else set()
        scored = [(ts * (1 + TITLE_RUN) if rowid in titled else ts, rowid) for ts, rowid in scored]
        res = []
        claims = any(r["signals"] and demotion(r["signals"]) != 1.0 for r in qrows.values())
        named = self.name_terms(terms) if claims else ()  # a claim record the query names is not demoted
        tmpl_on = TEMPLATE_W != 1.0 and "notes" not in _csv(f.get("source")) and not TEMPLATE_RE.match(q.strip())
        from principia import intent
        topical = short_topical(q, filters)
        lean_q = bool(LEAN_INTENT) and intent.classify(q) == "lean" and not (_csv(f.get("kind")) or _csv(f.get("type")))
        for ts, rowid in scored:
            r = qrows[rowid]
            w = 1 + LEAN_INTENT if lean_q and (r["kind"] == "formal" or r["subkind"] == "lean-file") else 1
            if r["source"] == "fringe":  # the fringe tier (principia/fringe.py) ranks below core
                w *= FRINGE_W
            tw = TEMPLATE_W if tmpl_on and r["source"] == "notes" and TEMPLATE_RE.match(r["title"] or "") else 1.0
            if topical and r["source"] in ("notes", "work"):  # our own writing doesn't outrank papers on a few-word topic
                w *= OWN_TOPICAL_W
            res.append((w * tw * ts * (1 + qw * (self.quality_of(r) - 0.5))
                        * (1.0 if named and names_it(r["title"], named) else demotion(r["signals"])), ts, r))
        res = cap_low_trust(res)
        res.sort(key=lambda x: (-x[0], x[2]["id"]))
        res = self.status_pins(q, f, res) + res
        out, seen, tcount, deferred = [], {}, {}, []
        pair_work = {}
        cap_on = PA_CAP > 0 and "pa" not in _csv(f.get("source"))
        explicit_kind = bool(_csv(f.get("kind")) or _csv(f.get("type")))
        for score, ts, r in res:
            key = self.work_key(r["id"], r["grp"])
            if not collapse and ts is not None and any(o["id"] == r["id"] for o in out):
                continue
            pair = pa_pair_key(r["id"]) if collapse else None
            if pair:  # the second page of a pair joins the first one's work (the ledger gives each its own)
                key = pair_work.setdefault(pair, key)
            if collapse and r["parent"] and not explicit_kind:
                key = self.grp_of(r["parent"])  # a statement joins its paper's work, not just the parent record
            if collapse and key in seen:
                h = seen[key]
                if h["id"] == r["id"]:
                    continue  # a pinned status hit met again in the ordinary list
                if self.heads(r, h) and not h.get("via"):
                    # the better copy (refereed record before preprint before card) heads its work
                    nh = self.hit(r, h["score"], h["snippet_label"], h["snippet"], terms, h["text_score"])
                    nh["sources"] = h["sources"]
                    nh["also"] = h["also"] + [h["id"]]
                    nh["signals"] = self.merge_signals(nh["signals"], h["signals"])
                    nh["quality"] = max(nh["quality"] or 0.0, h["quality"] or 0.0)
                    nh["trust"] = self.better_trust(nh["trust"], h["trust"])
                    nh["red_flags"] = list(dict.fromkeys(nh["red_flags"] + h["red_flags"]))
                    seen[key] = nh
                    out[out.index(h)] = nh
                    h = nh
                    if r["source"] not in h["sources"]:
                        h["sources"].append(r["source"])
                    continue
                self.join_copy(h, r)
                continue
            snip_label, snip = "", ""
            if ts is None:
                snip_label, snip = "status", status_note()
            elif r["rowid"] in body and (not rec.get(r["rowid"]) or body[r["rowid"]][0] > rec[r["rowid"]]):
                p, a, ln = body[r["rowid"]][1]
                snip_label, snip = "text", around(read_span(p, a, ln), terms)
            h = self.hit(r, score, snip_label, snip, terms, ts)
            if collapse and r["parent"] and not explicit_kind and r["parent"] != r["id"]:
                h["via"] = r["id"]
            seen[key] = h
            if cap_on and r["source"] == "pa" and len(out) < PA_TOP:
                tcount["pa"] = tcount.get("pa", 0) + 1
                if tcount["pa"] > PA_CAP:
                    deferred.append(h)  # follows the first PA_TOP, in score order
                    continue
            out.append(h)
            if len(out) >= n:
                break
        if deferred:
            out = out[:PA_TOP] + deferred + out[PA_TOP:]
        return out[:n]

    def quality_of(self, r):
        """Stored quality, with PageRank's share re-weighted when PR_SHARE differs from the build's 0.25 (papers with a tier)."""
        q = r["quality"] if r["quality"] is not None else 0.5
        if PR_SHARE != 0.25 and r["signals"] and '"tier"' in r["signals"]:
            sg = json.loads(r["signals"])
            if sg.get("tier"):
                q += (PR_SHARE - 0.25) * (sg.get("pagerank_norm", 0) - TIER_Q.get(sg["tier"], 0.5))
        return max(0.0, min(1.0, q))

    def grp_of(self, rid):
        c = self.__dict__.setdefault("_grp_cache", {})
        if rid not in c:
            row = self.db.execute("SELECT grp FROM records WHERE id=?", (rid,)).fetchone()
            c[rid] = self.work_key(rid, row[0] if row and row[0] else None)
        return c[rid]

    def heads(self, r, h):
        """Should record row `r` head the work's hit instead of the hit `h` (a copy of the same work)? By ledger role
        (vor < preprint < reprint < card < webpage); outside the ledger the old rule: a corpus record heads a non-corpus one."""
        if h["kind"] != "work" or r["kind"] != "work":
            return False
        mine, shown = (hexagon.supplement_base(paper_title(x)) is not None for x in (dict(r), h))
        if mine != shown:  # the paper heads its work, not its Lean/script supplement
            return shown
        m = self.membership()
        if m.work_of(r["id"]) and m.work_of(h["id"]):
            return m.rank(r["id"]) < m.rank(h["id"])
        return h["source"] != "corpus" and r["source"] == "corpus"

    @staticmethod
    def better_trust(a, b):
        return a if TRUST_Q.get((a or "").split(" ")[0], 0.5) >= TRUST_Q.get((b or "").split(" ")[0], 0.5) else b

    @staticmethod
    def merge_signals(into, other):
        """Signals belong to the work: a full-proof claim or retraction of any copy flags the hit (grp_claims,
        grp_retracted), and paper signals (tier, citations, PageRank) the shown copy lacks are taken from the other."""
        into = dict(into)
        if (other.get("claims_full_proof") or other.get("grp_claims")) and not into.get("claims_full_proof"):
            into["grp_claims"] = True
        if (other.get("retracted") or other.get("grp_retracted")) and not into.get("retracted"):
            into["grp_retracted"] = True
        for k, v in other.items():
            if k not in into and k not in ("red_flags", "claims_full_proof", "retracted") and not k.startswith("grp_"):
                into[k] = v
        return into

    def join_copy(self, h, r):
        """Fold another copy (record row `r`) of the work into hit `h`: its source, its id in `also`, merged signals."""
        if r["source"] not in h["sources"]:
            h["sources"].append(r["source"])
        if r["id"] != h["id"] and r["id"] not in h["also"]:
            h["also"].append(r["id"])
        sig = json.loads(r["signals"] or "{}")
        h["signals"] = self.merge_signals(h["signals"], sig)
        h["trust"] = self.better_trust(h["trust"], r["trust"])
        if r["quality"] is not None and (h["quality"] is None or r["quality"] > h["quality"]):
            h["quality"] = r["quality"]
        extra = [x for x in (sig.get("red_flags") or []) if x not in h["red_flags"]]
        h["red_flags"] += extra

    def status_pins(self, q, f, res):
        """For a query shaped like a full-proof claim (credibility.claim_query), the STATUS_K most-cited on-topic refereed
        papers (cited_by_others, i.e. not self-citations) go first, labelled 'status': the honest answer to "proof of the
        Collatz conjecture" is that it is open and where the real work is, not the best literal title match (which is
        a claimant). Filters apply; nothing else is reordered. Score: just above the best ordinary hit."""
        from principia import credibility
        if not STATUS_K or not credibility.claim_query(q):
            return []
        where, args = self.filters_sql(f)
        sql = ("SELECT * FROM records r WHERE r.kind='work' AND r.source='corpus' AND json_extract(r.signals,'$.tier')='A' "
               "AND json_extract(r.signals,'$.on_topic')=1" + "".join(" AND " + w for w in where) +
               " ORDER BY json_extract(r.signals,'$.cited_by_others') DESC, r.id LIMIT ?")
        top = res[0][0] if res else 1.0
        return [(top * (1 + 0.01 * (STATUS_K - i)), None, r)
                for i, r in enumerate(self.db.execute(sql, (*args, int(STATUS_K))))]

    def count(self, q, filters=None, pool=2000):
        """Number of records (collapsed groups not merged) matching q under filters: for the footer hints."""
        q, filters = qparse_split(q, filters)
        terms = terms_of(q)[:MAXTERMS]
        if not terms:
            return 0
        try:
            return len(set(self.rec_scores(terms, filters or {}, pool)) | set(self.body_scores(terms, filters or {}, pool)))
        except sqlite3.OperationalError:
            return 0

    def kind_counts(self, q, filters=None, pool=2000):
        q, filters = qparse_split(q, filters)
        terms = terms_of(q)[:MAXTERMS]
        if not terms:
            return {}
        rows = set(self.rec_scores(terms, filters or {}, pool)) | set(self.body_scores(terms, filters or {}, pool))
        out = {}
        rows = list(rows)
        for i in range(0, len(rows), 900):
            part = rows[i:i + 900]
            for k, c in self.db.execute(f"SELECT kind, count(*) FROM records WHERE rowid IN ({','.join('?' * len(part))}) "
                                        "GROUP BY kind", part):
                out[k] = out.get(k, 0) + c
        return out

    def hit(self, r, score, label="", snippet="", terms=(), text_score=None):
        sig = json.loads(r["signals"] or "{}")
        ids = json.loads(r["ids"] or "{}")
        if not snippet:
            snippet = around(r["text"] or "", terms) if terms else (r["text"] or "")[:240]
            label = label or ("statement" if r["kind"] == "statement" else "text")
        h = {"source": r["source"], "id": r["id"], "id_curie": r["cid"] if "cid" in r.keys() else None, "title": r["title"], "url": r["url"], "kind": r["kind"],
             "subkind": r["subkind"], "trust": r["trust"], "status": r["status"], "date": r["date"], "year": r["year"],
             "score": round(score, 3), "text_score": round(text_score, 3) if text_score is not None else None,
             "quality": r["quality"], "signals": sig, "red_flags": sig.get("red_flags") or [], "ids": idents.exportable(ids),
             "snippet": snippet, "snippet_label": label, "local_only": bool(r["local_only"]), "grp": r["grp"],
             "grp_weak": bool(r["grp_weak"]), "parent": r["parent"], "sources": [r["source"]], "also": [],
             "work": self.membership().work_of(r["id"]) or (self.membership().work_of(r["parent"]) if r["parent"] else None),
             "authors": json.loads(r["authors"] or "[]")}
        if ids.get("doi"):
            h["doi"] = ids["doi"][0]
        if ids.get("arxiv"):
            h["arxiv"] = ids["arxiv"][0]
        if r["source"] == "fringe":  # principia/fringe.py: the tier and what it hangs off
            ex = json.loads(r["extra"] or "{}")
            h.update(tier="fringe", fringe_of=ex.get("fringe_of") or [], fringe_reason=ex.get("fringe_reason"))
        if r["parent"] and r["parent"] != r["id"] and r["kind"] == "statement":
            row = self.db.execute("SELECT title, source FROM records WHERE id=?", (r["parent"],)).fetchone()
            if row:
                h["parent_title"] = short_cite(row["title"], row["source"])
        return h

    # ---- statistics for re-scoring live hits (lit all)
    def stats(self):
        if not hasattr(self, "_stats"):
            n = count_records(self.db)
            self._stats = dict(N=max(n, 1), df={})
        return self._stats

    def df(self, term):
        st = self.stats()
        if term not in st["df"]:
            st["df"][term] = self.idf(term)
        return st["df"][term]

    def score_text(self, terms, title, text, avg_title=12, avg_text=120, k1=1.2, b=0.75):
        """BM25 of an outside document (a live hit) with this index's document frequencies, so it lands on the same
        scale as rec scores: title weight W_TITLE, text W_TEXT."""
        N = self.stats()["N"]
        s = 0.0
        tt = re.findall(r"\w+", fold(title))
        xt = re.findall(r"\w+", fold(text))
        from principia.textfold import fold as _f  # noqa: F401
        stem = _stemmer()
        tt = [stem(w) for w in tt]
        xt = [stem(w) for w in xt]
        for t in terms:
            st = stem(t)
            n = self.df(t)
            idf = math.log(1 + (N - n + 0.5) / (n + 0.5))
            for toks, w, avg in ((tt, W_TITLE, avg_title), (xt, W_TEXT, avg_text)):
                f = toks.count(st)
                if f:
                    s += w * idf * f * (k1 + 1) / (f + k1 * (1 - b + b * len(toks) / avg))
        return s


def _stemmer():
    """A light suffix stripper close enough to porter for re-scoring short live texts."""
    def stem(w):
        for suf in ("ations", "ation", "ings", "ing", "ies", "es", "ed", "ly", "s"):
            if len(w) > len(suf) + 2 and w.endswith(suf):
                return w[:-len(suf)]
        return w
    return stem


# ---------------------------------------------------------------------- output
def fmt_hit(h, width=120):
    src = "+".join(h.get("sources") or [h["source"]])
    tag = f"{h['kind']}/{h['subkind']}" + (f" {h['trust']}" if h.get("trust") else "")
    title = h["title"][:width]
    if h.get("parent_title"):  # a bare "Lemma 5.2" says nothing: name the paper it is in
        title += f" in {h['parent_title']}" if h["source"] in CHILD_SOURCES else f" (in {h['parent_title']})"
    line = f"[{src}] {title} | {tag} | {h['id']}"
    if h.get("status") and h["status"] != "n/a":
        line += f" | {h['status']}"
    if h.get("red_flags"):
        line += "  !! " + "; ".join(h["red_flags"])
    if (h.get("signals") or {}).get("triage") == "untriaged":
        line += "  ~ untriaged (new, not yet reviewed)"
    if h.get("tier") == "fringe":
        fo = h.get("fringe_of") or []
        line += f"  ~ fringe ({h.get('fringe_reason') or '?'}; of {', '.join(fo[:4])}{f' +{len(fo) - 4}' if len(fo) > 4 else ''})"
    out = [line]
    if lean := lean_attached.card_line(h):  # Zenodo deposit, GitHub repo or arXiv ancillary files (#558)
        out.append("    " + lean)
    if h.get("snippet"):
        out.append(f"    {h.get('snippet_label') or 'match'}: {h['snippet'][:300]}")
    if h.get("url") and not str(h["url"]).startswith("work/"):
        out.append(f"    {h['url']}")
    kids = [x.split("#", 1)[1] for x in h.get("also") or []
            if "#" in x and x.split("#", 1)[0] == h["id"] and h["source"] in CHILD_SOURCES]
    if kids:  # the document heads its work; say which of its statements matched too
        out.append("    statements matched: " + ", ".join(kids[:4]))
    also = [x for x in h.get("also") or [] if "#" not in x]  # other copies of the same work (not its statements)
    if also:
        out.append("    also: " + ", ".join(also[:6]) + (f" (+{len(also) - 6})" if len(also) > 6 else ""))
    return "\n".join(out)


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser(prog="principia lit index", description="the unified local index (#276)")
    ap.add_argument("--build", action="store_true", help="build / refresh (incremental; default when the index is missing)")
    ap.add_argument("--rebuild", action="store_true", help="reingest every source")
    ap.add_argument("--parts", action="store_true", help="also build the partitioned per-population tables (implies --rebuild; "
                    "searched with PRINCIPIA_INDEX=v2, see docs/LIT-SEARCH.md)")
    ap.add_argument("--only", metavar="A,B", help="only these sources (corpus,stacks,aac,fc,oam,sc,md,atlas,ccc,pa,reservoir,github,notes,work)")
    ap.add_argument("--allow-failed", metavar="A,B", help="with --build: sources whose failure or emptying is known "
                    "(an outage, a retired source); anything else failing makes --build exit 1")
    ap.add_argument("--stats", action="store_true", help="record counts by source/kind, chunks, same_as groups (default)")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--export-public", metavar="OUT.jsonl.gz", help="write the public snapshot (principia/unified_export.py)")
    ap.add_argument("--import-public", nargs="?", const="", metavar="FILE|URL", help="import a public snapshot "
                    "(default: the latest release asset; fields, sources, licences and a standalone SQLite build: docs/DATASET.md)")
    ap.add_argument("--export-hf", metavar="OUTDIR", help="write a Hugging Face dataset folder from the public records "
                    "(card, one config per source, croissant.json; local only: docs/DATASET.md)")
    ap.add_argument("--export-web", metavar="OUTDIR", help="write the search page's range-readable SQLite + bootstrap.json "
                    "(principia/webindex.py; local only)")
    ap.add_argument("--from-snapshot", metavar="FILE", help="with --export-hf / --export-web: read this snapshot file instead of "
                    "the index")
    ap.add_argument("--no-snapshot", action="store_true", help="never download or import the public snapshot")
    a = ap.parse_args(argv)
    if a.parts:
        flags.override("PRINCIPIA_INDEX", "v2")
        a.rebuild = True
    if a.no_snapshot:
        flags.override("PRINCIPIA_NO_SNAPSHOT", "1")
    if a.export_public or a.import_public is not None or a.export_hf or a.export_web:
        from principia import unified_export
        return unified_export.main(argv)
    p = db_path()
    if not (a.build or a.rebuild) and not available(p):
        from principia import unified_export
        unified_export.ensure()  # a fresh clone: the public snapshot first (#282)
    rc = 0
    if a.build or a.rebuild or not available(p):
        allowed = set(_csv(a.allow_failed))
        built = build(p, _csv(a.only) or None, force=a.rebuild, allow=allowed,
                      log=lambda m: print(m, file=sys.stderr))
        stale = [r for r in built["stale"] if r["source"] not in allowed]
        late = [r for r in stale if r["expired"]]
        if stale:
            print("index: sources stale (last good rows kept): " + "; ".join(
                f"{r['source']} (since {r['since']}, last ok {r['last_ok']}: {r['error']})" for r in stale), file=sys.stderr)
        if late:
            print(f"index: sources failed: {', '.join(r['source'] for r in late)} (stale for over {STALE_LIMIT_DAYS:g} days)",
                  file=sys.stderr)
        known = [r["source"] for r in built["stale"] if r["source"] in allowed]
        if known:
            print(f"index: known outage (--allow-failed), last good rows kept: {', '.join(known)}",
                  file=sys.stderr)
        if built["warnings"]:
            print(f"index: warnings: {', '.join(built['warnings'])}", file=sys.stderr)
        rc = 1 if late else PARTIAL_RC if stale else 0
        from principia import chores_status  # one machine-readable line for ./p chores (only when it runs us)
        why = [f"sources failed (stale over {STALE_LIMIT_DAYS:g} days): {', '.join(r['source'] for r in late)}"] if late else []
        why += [f"sources stale (last good rows kept): {', '.join(r['source'] for r in stale if not r['expired'])}"] if len(stale) > len(late) else []
        why += [f"warnings: {', '.join(built['warnings'])}"] if built["warnings"] else []
        chores_status.emit("failed" if late else "partial" if why else "ok", "; ".join(why),
                           stale=[r["source"] for r in stale], allowed_failed=known)
    st = stats(p)
    if a.json:
        print(json.dumps(st, ensure_ascii=False))
        return rc
    print(f"unified index {p}: {st['records']} records, {st['chunks']} body chunks, {st['mb']} MB, built {st['built'] or 'never locally'}")
    from principia import unified_export
    if unified_export.info_line(p):
        print("  " + unified_export.info_line(p))
    print(f"  same_as groups: {st['same_as_groups']} ({st['same_as_records']} records; {st['weak']} joined by title+year only)"
          f"; records with red flags: {st['flagged']}")
    agg = {}
    for r in st["by"]:
        agg.setdefault(r["source"], []).append(f"{r['kind']}/{r['subkind']} {r['n']}")
    for s, parts in agg.items():
        print(f"  {s:10s} " + ", ".join(parts))
    return rc


_tune()


# ---------------------------------------------------------------------- callers (lit local / lit corpus / lit all)
def engine():
    """'unified' when the index is built and PRINCIPIA_LIT_ENGINE is not 'old' (the pre-#276 code path), else 'old'."""
    if flags.get("PRINCIPIA_LIT_ENGINE") == "old":
        return "old"
    from principia import unified_export  # first use: import the public snapshot (#282); else the repo's own files
    if unified_export.ensure():
        return "unified"
    if not _ENGINE_SAID[0]:  # never silent: the ranker that answers is the old one
        _ENGINE_SAID[0] = True
        why = "snapshot download disabled (PRINCIPIA_NO_SNAPSHOT)" if unified_export.disabled() else "no usable index and the snapshot download failed or is incompatible"
        print(f"lit: using the old engine: no usable unified index at {db_path()} ({why}); `./p lit index --build` or fix the download",
              file=sys.stderr)
    return "old"


_ENGINE_SAID = [False]


def source_counts(ix, q, filters=None, pool=3000):
    q, filters = qparse_split(q, filters)
    terms = terms_of(q)[:MAXTERMS]
    if not terms:
        return {}, {}
    try:
        rows = list(set(ix.rec_scores(terms, filters or {}, pool)) | set(ix.body_scores(terms, filters or {}, pool)))
    except sqlite3.OperationalError:
        return {}, {}
    by_src, by_kind = {}, {}
    for i in range(0, len(rows), 900):
        part = rows[i:i + 900]
        for s, k, c in ix.db.execute(f"SELECT source, kind, count(*) FROM records WHERE rowid IN "
                                     f"({','.join('?' * len(part))}) GROUP BY 1,2", part):
            by_src[s] = by_src.get(s, 0) + c
            by_kind[k] = by_kind.get(k, 0) + c
    return by_src, by_kind


def local_search(q, n=8, filters=None, path=None):
    """`lit local` on the unified index -> (hits, ran {source: matches}, hidden {source: matches not shown}, hint)."""
    ix = Index(path)
    try:
        hits = []
        pid = idents.parse(q) or id_aliases.parse_hexagon(q)
        if pid and pid[0] == "hexagon" and not ix.lookup(*pid, limit=1):
            pid = None  # a Hexagon id we don't hold: ordinary search still finds the notes naming it
        if pid:  # intent "id": the id map only; records that merely mention the id (memos, notes) follow only when nothing holds it
            hits = ix.lookup(*pid, limit=n, mentions=False) or ix.lookup(*pid, limit=n)
        elif re.fullmatch(r"[A-Z][\w']*(?:\.[\w']+)*", q.strip()) and ("." in q or re.search(r"[a-z][A-Z]", q)):
            hits = ix.lookup("lean", q.strip(), limit=3)  # a Lean-looking name: exact declarations first
        have = {h["id"] for h in hits}
        if not pid:
            hits += ledgersearch.search(q, filters, min(3, max(0, n - len(hits))))  # landed Lean names (#453)
            have = {h["id"] for h in hits}
            if zenodo_lean.wanted(filters):  # a lemma name of a .lean file attached to a paper's Zenodo deposit
                for rec_id, name in zenodo_lean.find(q, limit=max(0, n - len(hits))):
                    for h in ix.lookup("doi", f"10.5281/zenodo.{rec_id}", limit=1):
                        if h["id"] not in have:
                            hits.append({**h, "lean_match": name})
                            have.add(h["id"])
            hits += [h for h in ix.search(rosetta.expand_query(q), n, filters) if h["id"] not in have][:max(0, n - len(hits))]
        if pid:
            ran, kinds = {}, {}
            for h in hits:
                ran[h["source"]] = ran.get(h["source"], 0) + 1
        else:
            ran, kinds = source_counts(ix, q, filters)
            if led := sum(h["source"] == "ledger" for h in hits):
                ran["ledger"] = led
        shown = {}
        for h in hits:
            shown[h["source"]] = shown.get(h["source"], 0) + 1 + len(h.get("also") or [])
        hidden = {s: c - shown.get(s, 0) for s, c in ran.items() if c - shown.get(s, 0) > 0}
        hint = ""
        if pid and hits:
            more = len(ix.lookup(*pid, limit=50)) - len(hits)
            if more > 0:
                hint = f"{more} more records link to or mention this id (not shown for an id lookup)"
        if not (filters or {}).get("kind") and kinds:
            shown_k = {}
            for h in hits:
                shown_k[h["kind"]] = shown_k.get(h["kind"], 0) + 1
            hid_k = {k: c - shown_k.get(k, 0) for k, c in kinds.items() if c - shown_k.get(k, 0) > 0}
            tot = sum(hid_k.values())
            if tot:
                k, c = max(hid_k.items(), key=lambda kv: kv[1])
                if c >= 0.5 * tot and c >= 10:
                    hint = f"{c} more as --kind {k}"
        return hits, ran, hidden, hint
    finally:
        ix.close()


LIVE_TRUST = {"arxiv": "preprint", "zbmath": "refereed", "mo": "unreviewed", "mse": "unreviewed", "oeis": "curated",
              "exa": "unreviewed", "anon": "ai-written", "hex": "ai-written", "palomar": "lean-checked"}
LIVE_KIND = {"loogle": ("formal", "decl"), "leansearch": ("formal", "decl"), "oeis": ("statement", "sequence"),
             "mo": ("work", "webpage"), "mse": ("work", "webpage"), "gh": ("formal", "file"), "ghrepo": ("formal", "repo")}


def live_cids(ix, r):
    """Record ids a live hit stands for, through xref (external id -> canonical id -> records) and idmap: its DOI, arXiv id
    and OpenAlex id. [] when the index knows none of them."""
    keys = []
    if r.get("doi"):
        keys.append(f"doi:{r['doi'].lower()}")
    if r.get("arxiv"):
        keys.append("arxiv:" + re.sub(r"v\d+$", "", r["arxiv"].lower()))
    if r.get("openalex"):
        keys.append(f"openalex:{r['openalex']}")
    out = []
    for k in keys:
        for (cid,) in ix.db.execute("SELECT cid FROM xref WHERE rid=?", (k,)):
            out += [x[0] for x in ix.db.execute("SELECT id FROM records WHERE cid=? OR id=?", (cid, cid))]
        scheme, _, val = k.partition(":")
        out += [x[0] for x in ix.db.execute("SELECT rid FROM idmap WHERE scheme=? AND value=?", (scheme, val))]
    return list(dict.fromkeys(out))


def drop_local_twins(local_hits, remote, ix=None):
    """Live hits that are a copy of the same work as a local hit are dropped and their source joined onto the local hit.
    The join goes through the id: the live hit's DOI / arXiv / OpenAlex id is looked up in xref (and idmap), the records it
    names are mapped to their work (works ledger), and the local hit that is that work, or lists the record among its
    `also`, takes the source. With `ix` unset only the ids on the local hits are compared. Title matching is the
    fallback for live hits that carry no id at all (a live card with a truncated title): the same normalised title
    (>= 25 chars, one a prefix of the other) as a local hit that lists no DOI or arXiv id."""
    ids, titles, byrec = {}, [], {}
    for h in local_hits:
        if str(h.get("source", "")).startswith("CACHE"):
            continue
        for k in [h.get("id"), *(h.get("also") or [])]:
            if k:
                byrec[k] = h
        if h.get("work"):
            byrec.setdefault(h["work"], h)
        for scheme in ("doi", "arxiv"):
            for v in (h.get("ids") or {}).get(scheme) or []:
                ids[(scheme, str(v).lower())] = h
        t = norm_title(h.get("title") or "")
        if len(t) >= 25 and not any((h.get("ids") or {}).get(k) for k in ("doi", "arxiv")):
            titles.append((t, h))
    mem = ix.membership() if ix is not None else None
    keep = []
    for r in remote:
        twin = None
        if ix is not None:
            for rid in live_cids(ix, r):
                twin = byrec.get(rid) or byrec.get(mem.work_of(rid) or "")
                if twin is not None:
                    break
        if twin is None and r.get("doi"):
            twin = ids.get(("doi", r["doi"].lower()))
        if twin is None and r.get("arxiv"):
            twin = ids.get(("arxiv", re.sub(r"v\d+$", "", r["arxiv"].lower())))
        if twin is None and not r.get("doi") and not r.get("arxiv"):
            t = norm_title(r.get("title") or "")
            if len(t) >= 25:
                twin = next((h for lt, h in titles if lt.startswith(t) or t.startswith(lt)), None)
        if twin is None:
            keep.append(r)
            continue
        src = r["source"].split("+")[0]
        if src not in (twin.get("sources") or []):
            twin.setdefault("sources", []).append(src)
    return keep


def live_credibility(h, credibility):
    """The offline work_credibility rules for a live paper hit: a full-proof claim (flag, CLAIM_W via merge_live), a
    retraction/erratum notice in the title, and the venue class (a repository deposit is not refereed whatever the
    source says; a documented no-review publisher is flagged). Shown as `!!` flags, trust lowered, never a drop."""
    flags = list(h.get("red_flags") or [])
    bare, notice = title_notice(h.get("title") or "")
    if notice:
        h["signals"][notice] = True
        if notice == "retracted":
            flags.append("retracted")
    if credibility.claims_full_proof(bare, h.get("abstract") or ""):
        h["signals"]["claims_full_proof"] = True
        flags.append("claims full proof")
    vc = credibility.live_venue(h)
    if vc:
        h["signals"]["venue"] = vc
        if vc == "low-bar":
            flags.append("venue: low-bar publisher")
        if (h.get("trust") or "") in ("", "refereed", "curated"):
            h["trust"] = "unreviewed" if vc == "low-bar" else "preprint"
    elif (h.get("trust") or "") == "refereed" and h["signals"].get("claims_full_proof"):
        h["signals"]["nominal_review"] = True
        flags.append(NOMINAL_FLAG)
    if flags:
        h["red_flags"] = list(dict.fromkeys(flags))


def merge_live(q, local_hits, remote, path=None):
    """One list: local hits keep their unified score; each live hit gets score = bm25 of its title + abstract/snippet
    with the unified index's document frequencies, times the quality weight of its source's trust, times a scale
    fitted per query (median of local score / the same scorer on the local hits' title + snippet). Adds kind,
    subkind, trust, signals to live hits (the --json schema keeps every old key)."""
    terms = terms_of(q)[:MAXTERMS]
    ix = Index(path)
    remote = drop_local_twins(local_hits, remote, ix)
    try:
        # calibrate: the same outside-document scorer applied to the local hits, against their real scores
        ratios = []
        for h in local_hits:
            if h.get("score") and not str(h.get("source", "")).startswith("CACHE"):
                t = ix.score_text(terms, h.get("title") or "", h.get("snippet") or "")
                if t > 0:
                    ratios.append(h["score"] / t)
        ratios.sort()
        scale = ratios[len(ratios) // 2] if ratios else 1.0
        for h in remote:
            src = h["source"].split("+")[0]
            k, sk = LIVE_KIND.get(src, ("work", "paper"))
            h.setdefault("kind", k)
            h["record_kind"], h["subkind"] = k, sk
            h.setdefault("trust", LIVE_TRUST.get(src, ""))
            h.setdefault("signals", {})
            from principia import credibility
            if h.get("kind") == "work":
                live_credibility(h, credibility)
            ts = ix.score_text(terms, h.get("title") or "", (h.get("abstract") or "") + " " + (h.get("snippet") or ""))
            qual = TRUST_Q.get((h.get("trust") or "").split(" ")[0], 0.5)
            qual = max(0.0, qual - FLAG_PENALTY * len([x for x in h.get("red_flags") or [] if not x.startswith(("other sense", "venue:", NOMINAL_FLAG))]))
            h["score"] = round(scale * ts * (1 + QW * (qual - 0.5)) * (CLAIM_W if h["signals"].get("claims_full_proof") else 1.0), 3)
            h["live"] = True
    finally:
        ix.close()
    loc = [h for h in local_hits if not str(h.get("source", "")).startswith("CACHE")]
    cache = [h for h in local_hits if str(h.get("source", "")).startswith("CACHE")]
    if flags.get("PRINCIPIA_LIT_FUSION") == "fit":  # the old order: by the fitted score
        both = sorted(loc + remote, key=lambda h: -(h.get("score") or 0.0))
    else:
        from principia import intent
        both = rank_fusion(loc, remote, lean=intent.classify(q) == "lean")
    return both + cache



def _formal(h):
    return h.get("kind") == "formal" or h.get("subkind") in ("lean-file", "decl")


def rank_fusion(local, remote, lean=False):
    """Reciprocal rank fusion (#290, P10): the local list (already ranked by the index) and each live source's list (in
    the order its source gave) are merged by 1/(RRF_K + rank), times the record's quality factor (trust, red flags: the
    `score` / text-score ratio) and a relevance gate: (score / best score) ** RRF_REL. Without the gate the first hit of
    every source (a title that shares one word with the query) outranks the second-best local answer; the fitted scores
    are on one scale (merge_live), so the gate compares them fairly. A live hit that shares no word with the query
    (fitted score 0) goes after everything that does. lean: the query asks for a Lean declaration (principia.intent), so
    formal records (declarations, Lean files, repos) of either list get LEAN_INTENT extra, as in the local ranking."""
    top = max([h.get("score") or 0.0 for h in list(local) + list(remote)] or [0.0])

    def gate(h):
        return ((h.get("score") or 0.0) / top) ** RRF_REL if RRF_REL and top > 0 else 1.0
    fused, per_src = [], {}
    for i, h in enumerate(local, 1):
        fused.append((1.0 / (RRF_K + i) * gate(h) * (1 + LEAN_INTENT if lean and _formal(h) else 1), -i, h))
    for h in remote:
        src = (h.get("source") or "").split("+")[0]
        per_src[src] = per_src.get(src, 0) + 1
        r = per_src[src]
        w = 1.0 / (RRF_K + r) * gate(h) if (h.get("score") or 0) > 0 else 0.0
        trust_q = TRUST_Q.get((h.get("trust") or "").split(" ")[0], 0.5)
        fused.append((w * (1 + (QW if RRF_QW is None else RRF_QW) * (trust_q - 0.5)) * (1 + LEAN_INTENT if lean and _formal(h) else 1), -r, h))
    fused.sort(key=lambda x: (-x[0], x[1]))
    for sc, _, h in fused:
        h["fused"] = round(sc, 5)
    return [h for _, _, h in fused]
