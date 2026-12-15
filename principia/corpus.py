"""corpus: ranked local search over the prior-art index work/corpus/INDEX.jsonl (local-only, may be missing).

usage: principia lit corpus "<query>" [--n N] [--brief|--long] [--fulltext] [--json]
       principia prior <note-id | "free text"> [--n N]
       principia prior --sweep [--since ISO|--since-last] [--min-score S] [--authors all|others|mali] [--out FILE]
       (the sweep lives in principia/prior_sweep.py; procedure in docs/PRIOR-SWEEP.md)

`lit corpus --build-fts` builds work/corpus/fts.sqlite (SQLite FTS5: records + paper-body chunks, local only;
principia/corpus_fts.py); with it, `lit corpus` and `prior` rank by FTS5 bm25 (title 3, statements 1.5, abstract 1, best
body chunk 0.5) and show the best body chunk as the snippet (kind "text"); without it, the pure-Python path below.
`lit corpus`: BM25 over title (x3), abstract and statements (x1.5), a phrase boost, a bonus when the best
match is a numbered statement (Theorem/Lemma/...). Each hit: citation, year, refereed flag, id/link, and the
best matching statement or abstract snippet. --brief one line, --long also abstract + top statements.
--fulltext greps work/library/<key>/text.txt of the shown hits (gitignored) and shows matching lines.
`prior`: pulls a note (cached/API) or takes free text, extracts claim sentences (numbers, theorem/lemma/
"we prove"/equivalent) and constants (decimals with 4+ digits, integers with 5+ digits), ranks corpus papers
and says why each matched ("constant 0.96590 ~ 0.9659066 in Thm D"). Constants match to the stated digits
(rounding or truncation). It only ranks; read the paper before saying "known".
Index missing: one line `corpus index not built (see work/corpus/README.md)`; the source counts as skipped.
"""
import functools
import json
import math
import os
import re
import sys
from pathlib import Path

from principia import paths

MISSING = "corpus index not built (see work/corpus/README.md)"
STOP = set("a an and are as at be by for from has have in is it its of on or that the this to was we with which "
           "let any all not no if then there these those than such can may also into over under".split())
_CACHE = {}


class Missing(Exception):
    pass


def index_path():
    return Path(os.environ.get("PRINCIPIA_CORPUS_INDEX") or paths.ROOT / "work" / "corpus" / "INDEX.jsonl")


def library_dir():
    return Path(os.environ.get("PRINCIPIA_CORPUS_LIBRARY") or paths.LIBRARY)


def tokens(text):
    return list(_tokens(text or ""))


@functools.lru_cache(maxsize=None)  # statements are re-tokenised for every query claim; a sweep runs hundreds
def _tokens(text):
    out = []
    for w in re.findall(r"[a-z0-9]+(?:\.[0-9]+)?", (text or "").lower()):
        if w in STOP or len(w) < 2 and not w.isdigit():
            continue
        if len(w) > 3 and w.endswith("s") and not w.endswith("ss") and not w[-2].isdigit():
            w = w[:-1]
        out.append(w)
    return tuple(out)


def _stmt_label(s):
    k = {"Theorem": "Thm", "Proposition": "Prop", "Lemma": "Lem", "Corollary": "Cor", "Conjecture": "Conj"}.get(s.get("kind"), s.get("kind") or "")
    return f"{k} {s.get('num') or ''}".strip()


class Index:
    def __init__(self, recs):
        self.recs = recs
        self.docs, df = [], {}
        for r in recs:
            title = tokens(r.get("citation"))
            ab = tokens(r.get("abstract"))
            st = [tokens(s.get("text")) for s in r.get("statements") or []]
            tf = {}
            for w in title:
                tf[w] = tf.get(w, 0) + 3.0
            for w in ab:
                tf[w] = tf.get(w, 0) + 1.0
            for ts in st:
                for w in ts:
                    tf[w] = tf.get(w, 0) + 1.5
            ln = len(title) * 3 + len(ab) + sum(map(len, st)) * 1.5
            self.docs.append((tf, ln, set(w for ts in st for w in ts), set(ab) | set(title)))
            for w in tf:
                df[w] = df.get(w, 0) + 1
        self.df, self.N = df, max(len(recs), 1)
        self.avg = sum(d[1] for d in self.docs) / self.N or 1.0
        self._idf, self._pre, self._pool = {}, {}, {}

    def idf(self, w):
        v = self._idf.get(w)
        if v is None:
            n = self.df.get(w, 0)
            v = self._idf[w] = math.log(1 + (self.N - n + 0.5) / (n + 0.5))
        return v

    def pos(self, r):
        if not hasattr(self, "_pos"):
            self._pos = {id(x): i for i, x in enumerate(self.recs)}
        return self._pos[id(r)]

    def pool(self, r):
        """(where, number-string) pairs of a record, built once."""
        p = self._pool.get(id(r))
        if p is None:
            p = []
            for s in r.get("statements") or []:
                p += [(_stmt_label(s), m.group(1)) for m in NUM.finditer(s.get("text") or "")]
            p += [("abstract", m.group(1)) for m in NUM.finditer(r.get("abstract") or "")]
            p += [("constants list", c) for c in r.get("constants") or []]
            p = self._pool[id(r)] = [(w, v, v.strip(".")) for w, v in p]
        return p

    def pre(self, r):
        """Per-record data that does not depend on the query, built once: snippet candidates with their token
        sets, and the lowercased whitespace-normalised phrase haystack (a sweep scores hundreds of notes)."""
        p = self._pre.get(id(r))
        if p is None:
            cands = [(_stmt_label(s), s.get("text") or "", 1.25) for s in r.get("statements") or []]
            cands += [("abstract", x, 1.0) for x in re.split(r"(?<=[.!?])\s+", r.get("abstract") or "") if x]
            cands = [(lb, tx, w, frozenset(tokens(tx)), tx.lower()) for lb, tx, w in cands]
            low = " ".join(((r.get("citation") or "") + " | " + (r.get("abstract") or "") + " | "
                            + " | ".join(x.get("text") or "" for x in r.get("statements") or [])).lower().split())
            p = self._pre[id(r)] = (cands, low)
        return p

    def best_snippet(self, r, qt, phrase):
        """(score, label, text) of the statement or abstract sentence matching the most (idf-weighted) query terms."""
        best = (0.0, "", "")
        for label, text, w, tt, low in self.pre(r)[0]:
            sc = sum(self.idf(t) for t in qt if t in tt) * w
            if phrase and phrase in low:
                sc += 3
            if sc > best[0]:
                best = (sc, label, text)
        return best

    def search_fts(self, f, qt, phrase, n):
        """FTS5 path: bm25 over title (3) / abstract (1) / statements (1.5) plus the best body chunk at weight 0.5."""
        from principia import corpus_fts as cf
        rare = sorted(qt, key=lambda t: -self.idf(t))
        res = f.search(qt, qt if phrase else None, body_terms=rare)
        bykey = getattr(self, "_bykey", None)
        if bykey is None:
            bykey = self._bykey = {r.get("key"): r for r in self.recs}
        pre = []
        for key, d in res.items():
            r = bykey.get(key)
            if r is None:
                continue
            s = d["rec"] + cf.W_BODY * d["body"]
            if d["phrase"]:
                s += 0.5 * d["rec"] + 2
            if phrase and phrase in " ".join(d["chunk"].lower().split()):
                s += 1.5
            pre.append((s, r, d))
        pre.sort(key=lambda x: (-x[0], -(x[1].get("cited_by_count") or 0)))
        scored = []
        for s, r, d in pre[:max(3 * n, 12)]:
            ssc, label, text = self.best_snippet(r, qt, phrase)
            if label and label != "abstract":
                s += 0.4 * ssc
            elif d["chunk"]:
                label, text = "text", d["chunk"]
            scored.append((s, r, label, text))
        scored.sort(key=lambda x: (-x[0], -(x[1].get("cited_by_count") or 0)))
        return scored[:n]

    def search(self, q, n=8):
        qt = [t for t in dict.fromkeys(tokens(q))]
        phrase = " ".join(q.lower().split()) if len(qt) > 1 else ""
        if not qt:
            return []
        f = _fts()
        if f is not None:
            return self.search_fts(f, qt, phrase, n)
        k1, b = 1.4, 0.6
        scored = []
        for r, (tf, ln, stw, abw) in zip(self.recs, self.docs):
            s = 0.0
            for t in qt:
                f = tf.get(t)
                if f:
                    s += self.idf(t) * f * (k1 + 1) / (f + k1 * (1 - b + b * ln / self.avg))
            if s <= 0:
                continue
            if phrase:
                if phrase in self.pre(r)[1]:
                    s *= 1.5
                    s += 2 + (2 if phrase in (r.get("citation") or "").lower() else 0)
            ssc, label, text = self.best_snippet(r, qt, phrase)
            if label != "abstract" and label:
                s += 0.4 * ssc  # bonus for a statement hit
            scored.append((s, r, label, text))
        scored.sort(key=lambda x: (-x[0], -(x[1].get("cited_by_count") or 0)))
        return [(s, r, label, text) for s, r, label, text in scored[:n]]


def fts_path():
    from principia import corpus_fts
    return corpus_fts.fts_path(index_path())


def _fts():
    """Open FTS5 database or None (missing: the pure-Python BM25 below is the fallback)."""
    p = fts_path()
    if not p.is_file():
        return None
    key = (str(p), p.stat().st_mtime_ns)
    if _CACHE.get("fkey") != key:
        from principia import corpus_fts
        try:
            if _CACHE.get("fts"):
                _CACHE["fts"].close()
            _CACHE.update(fkey=key, fts=corpus_fts.Fts(p))
        except Exception:  # noqa: BLE001
            _CACHE.update(fkey=key, fts=None)
    return _CACHE.get("fts")


def build_fts():
    from principia import corpus_fts
    p = index_path()
    if not p.is_file():
        print(MISSING, file=sys.stderr)
        return 1
    corpus_fts.build(p, library_dir(), fts_path())
    _CACHE.pop("fkey", None)
    return 0


def load():
    p = index_path()
    if not p.is_file():
        raise Missing(MISSING)
    key = (str(p), p.stat().st_mtime_ns)
    if _CACHE.get("key") != key:
        recs = []
        with open(p, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line:
                    try:
                        recs.append(json.loads(line))
                    except ValueError:
                        pass
        _CACHE.update(key=key, idx=Index(recs))
    return _CACHE["idx"]


def link(r):
    ids = r.get("ids") or {}
    if ids.get("arxiv"):
        return "arXiv:" + ids["arxiv"]
    if ids.get("doi"):
        return "https://doi.org/" + ids["doi"]
    if ids.get("oa"):
        return "https://openalex.org/" + ids["oa"]
    return r.get("key") or ""


def around(text, qt, width=240):
    """A window of text centred on the first query-term match."""
    text = " ".join((text or "").split())
    low = text.lower()
    pos = [low.find(t) for t in qt if t in low]
    pos = [p for p in pos if p >= 0]
    start = max(0, (min(pos) if pos else 0) - width // 4)
    seg = text[start:start + width]
    return ("..." if start else "") + seg + ("..." if start + width < len(text) else "")


def make_hit(score, r, label, text, qt):
    return {"source": "corpus", "title": r.get("citation") or r.get("key"), "year": r.get("year"), "authors": [],
            "id": link(r), "url": link(r) if link(r).startswith("http") else None, "score": round(score, 2),
            "refereed": r.get("refereed"), "kind": label, "snippet": around(text, qt), "abstract": "",
            "library_key": r.get("library_key") if r.get("fulltext") == "y" else None,
            "statements": [{"label": _stmt_label(s), "text": s.get("text") or ""} for s in (r.get("statements") or [])[:3]],
            "full_abstract": r.get("abstract") or ""}


def search_hits(q, n=8):
    idx = load()
    qt = tokens(q)
    return [make_hit(s, r, label, text, qt) for s, r, label, text in idx.search(q, n)]


def fulltext_lines(h, q, maxn=3):
    """Up to maxn best lines of work/library/<key>/text.txt for the query terms, each with 1 line of context either side."""
    key = h.get("library_key")
    p = library_dir() / key / "text.txt" if key else None
    if not p or not p.is_file():
        return None
    qt = list(dict.fromkeys(tokens(q)))
    phrase = " ".join(q.lower().split())
    try:
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return None
    sc = []
    for i, ln in enumerate(lines):
        low = ln.lower()
        m = sum(1 for t in qt if t in low) + (2 if phrase and phrase in " ".join(low.split()) else 0)
        if m:
            sc.append((m, -i, i))
    sc.sort(reverse=True)
    out, used = [], set()
    for m, _, i in sc:
        if any(abs(i - j) < 3 for j in used):
            continue
        used.add(i)
        out.append((i + 1, [x.strip()[:200] for x in lines[max(0, i - 1):i + 2]]))
        if len(out) >= maxn:
            break
    return sorted(out)


def fmt_hit(h, mode="", q=""):
    ref = {"y": "refereed", "preprint": "preprint", "n": "unrefereed"}.get(h.get("refereed"), "?")
    head = f"[corpus] {h['title'][:140]} | {ref} | {h['id']}"
    if mode == "brief":
        return head
    lines = [head]
    if h.get("snippet"):
        lines.append(f"    {h['kind'] or 'match'}: {h['snippet']}")
    if mode == "long":
        for s in h.get("statements") or []:
            if s["label"] != h.get("kind"):
                lines.append(f"    {s['label']}: {' '.join(s['text'].split())[:240]}")
        if h.get("full_abstract") and h.get("kind") != "abstract":
            lines.append("    abstract: " + " ".join(h["full_abstract"].split())[:500])
    if mode == "fulltext":
        ft = fulltext_lines(h, q)
        if ft is None:
            lines.append("    (no full text in the library for this paper)")
        elif not ft:
            lines.append("    (full text has no line matching the query terms)")
        for ln, ctx in ft or []:
            lines.append(f"    text.txt:{ln}: " + " / ".join(ctx))
    return "\n".join(lines)


def run_lit(q, n, mode="", as_json=False):
    """`lit corpus` entry. Returns exit code."""
    try:
        hits = search_hits(q, n)
    except Missing as e:
        print(f"{e}  [skipped: corpus (index not built)]", file=sys.stderr)
        return 1
    if as_json:
        print(json.dumps({"query": q, "hits": hits}, ensure_ascii=False))
        return 0
    for h in hits:
        print(fmt_hit(h, mode, q))
    if not hits:
        print("(no hits)")
    return 0


# ---------------------------------------------------------------- prior

NUM = re.compile(r"(?<![\w.])(\d*\.\d+|\d{5,})(?![\w])")
KEYS = re.compile(r"\b(theorem|lemma|proposition|corollary|we prove|we show|proved|equivalent|if and only if|iff|"
                  r"bound|constant|conjecture|density|asymptotic|at least|at most)\b", re.I)


def _ndigits(s):
    return sum(c.isdigit() for c in s)


def constants_of(text):
    out = []
    for m in NUM.finditer(text or ""):
        s = m.group(1)
        if "." in s and _ndigits(s) < 4:
            continue
        if "." not in s and (len(s) == 4 or 1900 <= int(s) <= 2100):
            continue
        s = s.strip(".")
        if s and s not in out:
            out.append(s)
    return out


def num_match(a, b):
    """Do two decimal strings agree to the digits of the shorter one (rounding or truncation)?"""
    if ("." in a) != ("." in b):
        return False
    if "." not in a:
        return a == b
    da, db = len(a.split(".")[1]), len(b.split(".")[1])
    d = min(da, db)
    if d < 3:
        return False
    try:
        return abs(float(a) - float(b)) <= 10.0 ** (-d) * 1.0001
    except ValueError:
        return False


def claims_of(text):
    text = re.sub(r"```.*?```", " ", text or "", flags=re.S)
    text = re.sub(r"[`*_#>|]", " ", text)
    text = re.sub(r"\bn-[0-9a-f]{6,}\b|https?://\S+", " ", text)
    out = []
    for s in re.split(r"(?<=[.!?])\s+(?=[A-Z(\\$])|\n+", text):
        s = " ".join(s.split())
        if len(s) < 25 and not constants_of(s):
            continue
        if constants_of(s) or KEYS.search(s) or re.search(r"\d", s):
            out.append(s[:400])
    return out[:30]


def prior_text(arg):
    """The note body for a note id (cache, then API), else the argument itself."""
    if re.fullmatch(r"n-[0-9a-f]+", arg):
        from principia import notefetch
        try:
            idx = notefetch.load_index()
            slug = idx["notes"].get(arg)
            body = notefetch.cached_body(slug) if slug else None
            sec = notefetch.section(body, arg) if body else None
            if sec:
                return sec
        except Exception:  # noqa: BLE001
            pass
        from principia import api
        return (api.note(arg) or {}).get("body") or ""
    return arg


def prior(text, n=8):
    idx = load()
    consts = constants_of(text)
    claims = claims_of(text)
    agg = {}  # record index -> {"score", "why": [(w, str)]}

    def add(i, w, why):
        a = agg.setdefault(i, {"score": 0.0, "why": []})
        a["score"] += w
        if why not in [x for x in a["why"]]:
            a["why"].append(why)

    for i, r in enumerate(idx.recs):
        pool = idx.pool(r) if consts else ()
        for c in consts:
            for where, v, vs in pool:
                if num_match(c, vs):
                    name = (r.get("citation") or "")
                    add(i, 5 + min(_ndigits(c), 8) * 0.5, f"constant {c} matches {_short(name)} {where} ({v})")
                    break
    for cl in claims:
        qt = tokens(cl)
        if len(qt) < 3:
            continue
        for s, r, label, txt in idx.search(cl, 3):
            i = idx.pos(r)
            add(i, min(s, 12) * 0.4, f"claim \"{cl[:70]}\" ~ {label}: {around(txt, qt, 110)}")
    ranked = sorted(agg.items(), key=lambda kv: -kv[1]["score"])[:n]
    return [(idx.recs[i], a["score"], a["why"]) for i, a in ranked], consts, claims


def _short(cite):
    m = re.match(r"(.*?) \((\d{4})\)", cite or "")
    if not m:
        return (cite or "")[:40]
    au = m.group(1).split(",")[0].split(" and ")[0].split()[-1] if m.group(1) else ""
    return f"{au} {m.group(2)}"


def prior_main(argv):
    if "--sweep" in argv:
        from principia import prior_sweep
        return prior_sweep.main(argv)
    n, args = 8, []
    it = iter(argv)
    for a in it:
        if a == "--n":
            n = int(next(it, 8))
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        else:
            args.append(a)
    if not args:
        print('usage: principia prior <note-id | "free text"> [--n N]', file=sys.stderr)
        return 2
    try:
        text = prior_text(" ".join(args))
    except Exception as e:  # noqa: BLE001
        print(f"prior: could not read the note ({type(e).__name__}: {e})", file=sys.stderr)
        return 1
    try:
        rows, consts, claims = prior(text, n)
    except Missing as e:
        print(e, file=sys.stderr)
        return 1
    print(f"prior: {len(claims)} claim sentence(s), constants: {', '.join(consts) or 'none'}")
    for r, sc, why in rows:
        print(f"[{sc:5.1f}] {r.get('citation', '')[:130]} | {link(r)}")
        for w in why[:3]:
            print(f"        - {w}")
    if not rows:
        print("(no matches)")
    return 0


def main(argv=None):
    return prior_main(list(sys.argv[1:] if argv is None else argv))
