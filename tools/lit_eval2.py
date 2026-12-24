#!/usr/bin/env python3
"""Eval v2 for the offline literature index: sampled real queries, pooled rankers, graded judgements, nDCG + paired tests.

  python3 -I tools/lit_eval2.py <command> [options]        (method, rubric and the C-set rule: tests/eval/v2/README.md)

  sample      log/lit_queries.jsonl -> tests/eval/v2/sample.jsonl   (clean, dedupe, classify, stratify, A/B/C split)
  mine        reformulation pairs in the log -> log/lit_eval2/miss_candidates.jsonl (gold review)
  pool        run several rankers over the sample -> tests/eval/v2/pools.jsonl (who found what; judges never see it)
  batches     pools -> log/lit_eval2/batches/<qid>.json   (one query + shuffled, system-blind items; local only)
  validate    check judge output files; collect -> tests/eval/v2/qrels.jsonl; adjudicate -> batches of disagreements
  kappa       weighted Cohen's kappa per judge pair
  calibrate   ~100 pairs every judge model grades (haiku, sonnet, opus) -> batches_calib/; calib-report: per-model kappa,
              kappa vs the human grades, and how much nDCG@10 / the system ranking move when grades are swapped
  run         score a ranker config on sample + gold queries -> a run file (json)
  report      nDCG@10, MRR, recall@k per tier (gold / silver) for one run file
  compare     A.json B.json: paired deltas, bootstrap CI, randomization p, verdict (a silver-only gain is not a win)
  spotcheck   build the human spot-check page (spotcheck-score: human vs judge agreement)

Stdlib only. No command calls a model.
"""
import io
import pathlib
import argparse
import collections
import contextlib
import datetime
import hashlib
import html
import importlib.util
import json
import math
import os
import random
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)  # `python3 -I tools/lit_eval2.py ...` (the documented call) has no repo root on sys.path
from principia import flags  # noqa: E402
V2 = os.path.join(ROOT, "tests", "eval", "v2")
LOCAL_DIR = os.path.join(ROOT, "log", "lit_eval2")


def default_log():
    """The query log: $PRINCIPIA_LIT_LOG, else this checkout's log/lit_queries.jsonl, else (a worktree has only a stub) the main checkout's."""
    e = flags.get("PRINCIPIA_LIT_LOG")
    own = os.path.join(ROOT, "log", "lit_queries.jsonl")
    if e:
        return e
    try:
        common = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"], cwd=ROOT, capture_output=True, text=True, timeout=30).stdout.strip()
        main = os.path.join(os.path.dirname(common), "log", "lit_queries.jsonl")
        if os.path.isfile(main) and os.path.getsize(main) > (os.path.getsize(own) if os.path.isfile(own) else 0):
            return main
    except OSError:
        pass
    return own


DEFAULT_LOG = default_log()
SEED = "lit-eval2-1"
GRADES = (0, 1, 2, 3)
REL = 2  # grade counted as "relevant" for MRR / recall

_spec = importlib.util.spec_from_file_location("lit_eval", os.path.join(ROOT, "tools", "lit_eval.py"))
lit_eval = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lit_eval)


def sha(s):
    return hashlib.sha1(s.encode("utf-8")).hexdigest()


def read_jsonl(path):
    out = []
    if not os.path.isfile(path):
        return out
    for l in io.StringIO(pathlib.Path(path).read_text(encoding="utf-8")):
        l = l.strip()
        if l and not l.startswith("#"):
            out.append(json.loads(l))
    return out


def write_jsonl(path, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")


# ------------------------------------------------------------------ 1. cleaning, classification, sampling
JUNK_QUERIES = {"x", "xx", "zzz", "foo", "bar", "test", "asdf", "a", "q"}
STOP = set("a an and are as at be by for from in is it of on or that the this to with via using into over under about".split())
LIVE = {"arxiv", "s2", "openalex", "crossref", "zbmath", "exa", "mo", "mse", "oeis", "cites", "refs"}
KINDS = ("id", "lean", "author", "known_item", "claim", "topic")


def norm_query(q):
    q = re.sub(r"\s+", " ", (q or "").strip().casefold())
    return q.strip(" \t\"'.,;:")


def toks(q):
    return [t for t in re.findall(r"[a-z0-9][a-z0-9^+.\-/']*", norm_query(q)) if t not in STOP]


def source_group(src):
    if src == "all":
        return "all"
    if src in ("local", "corpus"):
        return "local"
    if src in LIVE:
        return "live"
    return "special"


def plain_query(q):
    """The words of a query without live-API syntax (au: abs: ti: cat: prefixes, AND/OR/NOT, quotes, --msc 11B83 flags)."""
    q = re.sub(r"\s--\w+(?:\s+[^\s-]\S*)?", " ", " " + (q or ""))
    q = re.sub(r"\b(?:au|abs|ti|cat|all|py|cc):", " ", q)
    q = re.sub(r"\b(?:AND|OR|NOT)\b", " ", q).replace('"', " ")
    return re.sub(r"\s+", " ", q).strip()


def clean_log(rows, eval_queries=(), burst=5):
    """Drop rows that are not real searches: empty/junk queries, replays of regression cases (tests/eval/lit_queries.jsonl:
    they are already gold), and untagged rows inside same-second bursts of >= `burst` rows (test suites, eval runs).
    Worker-tagged rows are always kept. -> (kept rows, drop counts by reason)."""
    ev = {norm_query(q) for q in eval_queries}
    per_ts = collections.Counter(r.get("ts") for r in rows)
    kept, drops = [], collections.Counter()
    for r in rows:
        plain = plain_query(r.get("query"))
        nq = norm_query(plain)
        tagged = bool(r.get("worker"))
        if len(nq) < 3 or nq in JUNK_QUERIES:
            drops["junk"] += 1
        elif nq in ev:
            drops["eval-replay"] += 1
        elif not tagged and per_ts[r.get("ts")] >= burst:
            drops["burst"] += 1
        else:
            kept.append(dict(r, nq=nq, query=plain, raw=r.get("query")))
    return kept, dict(drops)


STACKS_TAG = re.compile(r"^(?:tag\s*)?[0-9][0-9A-Z]{3}$")
ID_PATS = [re.compile(p, re.I) for p in (
    r"^n-[0-9a-f]{6,}$", r"^(arxiv:)?\d{4}\.\d{4,5}(v\d+)?$", r"^(arxiv:)?[a-z\-]+(\.[a-z]+)?/\d{7}$", r"^(doi:)?10\.\d{4,9}/\S+$",
    r"^zbl\s*\d", r"^w\d{6,}$", r"^(doi|arxiv|openalex|isbn|zbmath|mr):\S+")]
LEAN_PAT = re.compile(r"(?:\b[A-Z][a-z]+(?:[A-Z][a-z0-9]+)+\b|\b(?:Nat|Int|Real|ZMod|Finset|Mathlib|Polynomial)\.\w+)")
LEAN_WORDS = {"lean", "lean4", "mathlib", "loogle", "formalization", "formalisation", "sorry", "decl", "namespace"}
CLAIM_WORDS = {"proves", "proved", "proof", "shows", "prove", "impossible", "bound", "bounds", "upper", "lower", "converges", "implies",
               "iff", "equivalent", "unconditional", "conditional", "exists", "every", "all", "almost", "no", "cannot", "undecidable"}
TOPIC_WORDS = {"collatz", "problem", "conjecture", "stopping", "density", "orbit", "orbits", "cycle", "cycles", "map", "sets", "set"}


def classify(q, source="", authors=None, titles=None):
    """Heuristic kind of a query (seeds an intent layer; deliberately simple): id, lean, author, known_item, claim, topic.
    `authors`: set of lower-case surnames; `titles`: list of frozensets of title tokens of works (known-item test)."""
    s = (q or "").strip()
    nq = norm_query(s)
    t = toks(s)
    if any(p.match(s) for p in ID_PATS) or STACKS_TAG.match(s):
        return "id"
    if source in ("loogle", "leansearch", "reservoir", "tc", "axiom") or LEAN_PAT.search(s) or (set(nq.split()) & LEAN_WORDS):
        return "lean"
    words = re.findall(r"[^\W\d_]+", s)
    if re.match(r"^(au|author):", nq):
        return "author"
    if 1 <= len(words) <= 4 and len(t) == len(words) and not (set(t) & TOPIC_WORDS):
        if authors:
            if sum(w.casefold() in authors for w in words) >= max(1, len(words) - 1):
                return "author"
        elif source in ("zbmath", "crossref", "s2", "openalex", "exa") and all(w[:1].isupper() for w in words):
            return "author"
    if len(words) <= 2 and len(t) == len(words) and source in ("ccc", "palomar", "crossref", "s2", "openalex", "exa", "zbmath") \
            and words and words[0][:1].isupper() and not (set(t) & TOPIC_WORDS):
        return "author"
    if titles and len(t) >= 3:
        qs = set(t)
        for ts in titles:
            if len(qs & ts) >= 0.8 * len(qs) and len(ts) <= len(qs) + 3:
                return "known_item"
    if re.search(r"\(?\b(?:19|20)\d\d\b\)?", s) and len(t) >= 2 and re.search(r"\b[A-Z][a-z]+", s):
        return "known_item"  # "Steiner 1977 ...", "Terras (1976)"
    if len(t) >= 6 and (CLAIM_WORDS & set(t) or re.search(r"[=<>]|\d+\.\d+|\b\d+\s*[/^]\s*\d+", s)):
        return "claim"
    return "topic"


def build_queries(kept, authors=None, titles=None):
    """Distinct normalised queries with counts, sources, workers, first timestamp, kind, source group."""
    by = {}
    for r in kept:
        d = by.setdefault(r["nq"], dict(query=r["query"].strip(), nq=r["nq"], n=0, sources=collections.Counter(),
                                        workers=set(), ts=r.get("ts", "")))
        d["n"] += 1
        d["sources"][r["source"]] += 1
        if r.get("worker"):
            d["workers"].add(r["worker"])
        d["ts"] = min(d["ts"], r.get("ts", ""))
    out = []
    for d in by.values():
        if len(toks(d["query"])) == 1 and source_group(sorted(d["sources"].items(), key=lambda kv: (-kv[1], kv[0]))[0][0]) in ("live", "special") \
                and not re.fullmatch(r"[A-Z][a-z]+|n-[0-9a-f]+|\S*\d\S*", d["query"].strip()):
            continue  # a bare common word typed into a remote/specialised source has no intent we could judge
        prim = sorted(d["sources"].items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
        out.append(dict(query=d["query"], nq=d["nq"], n=d["n"], source=prim, sgroup=source_group(prim),
                        agent=bool(d["workers"]), ts=d["ts"], kind=classify(d["query"], prim, authors, titles)))
    return sorted(out, key=lambda x: x["nq"])


def split_of(nq):
    """The frozen split. C: sha1('c-set|'+query)[0] < 64 (25%), decided by the query text alone, so it never moves when the
    log grows; the rest is A (tuning) or B (held out) by the parity of byte 1."""
    h = hashlib.sha1(("c-set|" + nq).encode("utf-8")).digest()
    if h[0] < 64:
        return "C"
    return "A" if h[1] % 2 == 0 else "B"


def qid_of(nq):
    return "s" + sha(nq)[:8]


QUOTA = {"id": 25, "lean": 35, "author": 30, "known_item": 45, "claim": 40}


def stratified_sample(queries, total=300, seed=SEED, quota=None):
    """~total queries: per kind a floor quota (rest to `topic`), within a kind round-robin over source groups in seeded order."""
    quota = dict(QUOTA if quota is None else quota)
    pools = {k: [q for q in queries if q["kind"] == k] for k in KINDS}
    take = {k: min(quota.get(k, 0), len(pools[k])) for k in KINDS if k != "topic"}
    take["topic"] = min(len(pools["topic"]), max(0, total - sum(take.values())))
    left = total - sum(take.values())  # short kinds hand their share on to the others, topics first
    for k in ("topic", "known_item", "claim", "lean", "author", "id"):
        if left <= 0:
            break
        extra = min(left, len(pools[k]) - take[k])
        take[k] += extra
        left -= extra
    out = []
    for k in KINDS:
        by = collections.defaultdict(list)
        for q in sorted(pools[k], key=lambda x: sha(seed + "|" + x["nq"])):
            by[q["sgroup"]].append(q)
        groups = sorted(by, key=lambda g: (-len(by[g]), g))
        pick = []
        while len(pick) < take[k] and any(by[g] for g in groups):
            for g in groups:
                if by[g] and len(pick) < take[k]:
                    pick.append(by[g].pop(0))
        out += pick
    return [dict(q, qid=qid_of(q["nq"]), split=split_of(q["nq"])) for q in sorted(out, key=lambda x: x["nq"])]


# ------------------------------------------------------------------ 2. miss mining
def _stem(t):
    return re.sub(r"(ing|ed|es|s)$", "", t) if len(t) > 4 else t


def overlap(a, b):
    sa, sb = {_stem(t) for t in toks(a)}, {_stem(t) for t in toks(b)}
    if not sa or not sb:
        return 0.0
    inter = len(sa & sb)
    return max(inter / len(sa | sb), 0.8 * inter / min(len(sa), len(sb)) if min(len(sa), len(sb)) >= 2 else 0.0)


def _epoch(ts):
    return datetime.datetime.strptime(ts, "%Y-%m-%dT%H:%M:%S").replace(tzinfo=datetime.timezone.utc).timestamp()


def mine_pairs(kept, window=180, min_overlap=0.34):
    """Reformulations: the same worker (untagged rows count as one interactive session) searches again within `window`
    seconds with a different but overlapping query. The first query probably missed. -> list of dicts, best first."""
    rows = sorted(kept, key=lambda r: r["ts"])
    seen, out = set(), []
    for i, a in enumerate(rows):
        for b in rows[i + 1:]:
            dt = _epoch(b["ts"]) - _epoch(a["ts"])
            if dt > window:
                break
            if (a.get("worker") or "") != (b.get("worker") or "") or b["nq"] == a["nq"]:
                continue
            ov = overlap(a["query"], b["query"])
            if ov < min_overlap or (a["nq"], b["nq"]) in seen:
                continue
            seen.add((a["nq"], b["nq"]))
            out.append(dict(q1=a["query"], q2=b["query"], dt=int(dt), worker=a.get("worker") or "", src1=a["source"], src2=b["source"],
                            overlap=round(ov, 2), ts=a["ts"]))
            break  # nearest reformulation of this query only
    return sorted(out, key=lambda p: (-p["overlap"], p["dt"], p["q1"]))


# ------------------------------------------------------------------ 3. rankers and pooling
class Searcher:
    """In-process rankers over the main unified index (read-only). `main` is what `./p lit local` returns."""

    SYSTEMS = ("main", "bm25", "pop_work", "pop_statement", "pop_formal", "pop_internal")
    POP = {"pop_work": "work", "pop_statement": "statement", "pop_formal": "formal", "pop_internal": "internal"}

    def __init__(self, path=None):
        sys.path.insert(0, ROOT)
        from principia import unified
        self.u = unified
        self.path = path

    @contextlib.contextmanager
    def _bm25_mode(self):
        keep = {k: getattr(self.u, k) for k in ("W_BODY", "DEC_BONUS", "HQ_K", "STATUS_K", "LEAN_INTENT")}
        for k in keep:
            setattr(self.u, k, 0.0)
        try:
            yield
        finally:
            for k, v in keep.items():
                setattr(self.u, k, v)

    def search(self, system, q, n=10):
        u = self.u
        if system == "main":
            return u.local_search(q, n, {}, self.path)[0][:n]
        ix = u.Index(self.path)
        try:
            if system == "bm25":
                with self._bm25_mode():
                    return ix.search(q, n, {}, qw=0.0)
            if system in self.POP:
                return ix.search(q, n, {"kind": self.POP[system]})
            raise ValueError("unknown system " + system)
        finally:
            ix.close()

    def corpus_scope(self, q, n=10):
        from principia import corpus
        return corpus.unified_hits(q, n)


def doc_key(h):
    return h.get("grp") or h.get("id") or h.get("key") or h.get("title") or ""


def ident_of(h):
    return lit_eval.identity(h)


POOL_DEPTH = {"main": 10, "bm25": 10, "pop_work": 5, "pop_statement": 5, "pop_formal": 3, "pop_internal": 3}


def pool_query(search, q, depth=None):
    """-> {doc: {"rep": record id, "sys": {system: rank}}} over every system. `search(system, q, n)` returns hit dicts."""
    depth = depth or POOL_DEPTH
    docs = {}
    for system, n in depth.items():
        for r, h in enumerate(search(system, q, n)[:n], 1):
            d = docs.setdefault(doc_key(h), dict(rep=h.get("id") or doc_key(h), sys={}))
            d["sys"].setdefault(system, r)
    return docs


# ------------------------------------------------------------------ 4. batches, judge output, qrels
def item_label(qid, doc):
    return sha(f"item|{qid}|{doc}")[:6]


def snippet_text(text, n=700):
    t = re.sub(r"\s+", " ", text or "").strip()
    return t if len(t) <= n else t[:n].rsplit(" ", 1)[0] + " ..."


ID_KINDS = ("id", "known_item")


def batch_output_format(qid, items):
    """The output_format example of a batch: the labels of the items actually in it."""
    return {"qid": qid, "judge": "<your judge id, e.g. haiku-a>", "grades": {it["item"]: "0|1|2|3" for it in items[:2]}}


def make_batch(qid, query, kind, items, seed=SEED):
    """items: [{"doc", "title", "text", "kind", "source", "year", "authors"}] -> system-blind batch with opaque, shuffled labels."""
    its = [{"item": item_label(qid, i["doc"]), "title": i["title"], "kind": i.get("kind", ""), "source": i.get("source", ""),
            "year": i.get("year"), "authors": (i.get("authors") or [])[:4], "text": snippet_text(i.get("text"))} for i in items]
    if kind in ID_KINDS:  # a judge can only tell whether a record IS the looked-up item if it sees the record id
        for it, src in zip(its, items):
            it["id"] = src.get("id") or ""
            it["ids"] = src.get("ids") or {}  # external ids of the record: arxiv, doi, openalex, ...
    its.sort(key=lambda x: sha(f"{seed}|{qid}|{x['item']}"))
    return {"qid": qid, "query": query, "query_kind": kind, "rubric": "tests/eval/v2/RUBRIC.md", "items": its,
            "output_format": batch_output_format(qid, its)}


def validate_judgement(batch, out, partial=False):
    """Problems of a judge output against its batch ([] when fine). `partial`: the file may grade only some items
    (an adjudicator grades the disputed ones only), but must still grade at least one and nothing unknown."""
    probs = []
    if not isinstance(out, dict):
        return ["output is not a JSON object"]
    if out.get("qid") != batch["qid"]:
        probs.append(f"qid {out.get('qid')!r} != {batch['qid']!r}")
    if not isinstance(out.get("judge"), str) or not re.fullmatch(r"[\w.\-]{1,40}", out.get("judge") or ""):
        probs.append("judge must be a short id like haiku-a")
    g = out.get("grades")
    if not isinstance(g, dict):
        return probs + ["grades must be an object {item: grade}"]
    want = {i["item"] for i in batch["items"]}
    if partial and not g:
        probs.append("no grades")
    if not partial and want - set(g):
        probs.append("missing items: " + ",".join(sorted(want - set(g))[:5]))
    if set(g) - want:
        probs.append("unknown items: " + ",".join(sorted(set(g) - want)[:5]))
    for k, v in g.items():
        if isinstance(v, bool) or not isinstance(v, int) or v not in GRADES:
            probs.append(f"item {k}: grade {v!r} is not 0, 1, 2 or 3")
    return probs


def consensus(grades, adj=None):
    """One grade from independent judges' grades {judge: g} and an optional adjudicator grade. Equal -> that; differing by 1 ->
    the lower (conservative); differing by 2+ -> the adjudicator's grade, else None (unresolved, left out of the qrels)."""
    gs = list(grades.values())
    if not gs:
        return None
    if max(gs) - min(gs) >= 2:
        return adj
    return min(gs)


def weighted_kappa(a, b, k=4):
    """Quadratic-weighted Cohen's kappa of two equal-length grade lists (None when undefined)."""
    n = len(a)
    if n == 0 or n != len(b):
        return None
    obs = [[0.0] * k for _ in range(k)]
    for x, y in zip(a, b):
        obs[x][y] += 1
    ra = [sum(obs[i]) for i in range(k)]
    rb = [sum(obs[i][j] for i in range(k)) for j in range(k)]
    num = den = 0.0
    for i in range(k):
        for j in range(k):
            w = ((i - j) / (k - 1)) ** 2
            num += w * obs[i][j]
            den += w * ra[i] * rb[j] / n
    return None if den == 0 else round(1 - num / den, 4)


# ------------------------------------------------------------------ 5. metrics
def dcg(grades):
    return sum((2 ** g - 1) / math.log2(i + 2) for i, g in enumerate(grades))


def ndcg_at(ranked_grades, all_grades, k=10):
    """nDCG@k with gain 2^g - 1; ideal from every judged grade of the query. None when nothing relevant is known."""
    ideal = dcg(sorted((g for g in all_grades if g > 0), reverse=True)[:k])
    return None if ideal == 0 else dcg(ranked_grades[:k]) / ideal


def mrr_of(ranked_grades, rel=REL, k=10):
    for i, g in enumerate(ranked_grades[:k], 1):
        if g >= rel:
            return 1 / i
    return 0.0


def recall_at(ranked_grades, all_grades, k, rel=REL):
    tot = sum(1 for g in all_grades if g >= rel)
    return None if tot == 0 else sum(1 for g in ranked_grades[:k] if g >= rel) / tot


def gold_grade(ident, expect):
    e = [x.lower() for x in expect]
    return 3 if any(x in ident for x in e) else 0


def per_query_metrics(run, qrels, gold):
    """run: {qid: [{"doc","ident"}]}; qrels: {qid: {doc: grade}} (silver); gold: {qid: {"expect": [...]}}.
    -> {qid: {tier, ndcg, mrr, r5, r10, judged}} for every query with something relevant on record."""
    out = {}
    for qid, docs in run.items():
        if qid in gold:
            gs = [gold_grade(d["ident"], gold[qid]["expect"]) for d in docs]
            gs = [g if g and not any(gs[:i]) else 0 for i, g in enumerate(gs)]  # one expected answer: only its first hit counts (twins don't inflate nDCG/recall)
            out[qid] = dict(tier="gold", ndcg=ndcg_at(gs, [3]), mrr=mrr_of(gs), r5=recall_at(gs, [3], 5), r10=recall_at(gs, [3], 10),
                            rank=next((i for i, g in enumerate(gs, 1) if g), 0), judged=1.0)
        elif qid in qrels:
            q = qrels[qid]
            gs = [q.get(d["doc"], 0) for d in docs[:10]]
            seen = sum(1 for d in docs[:10] if d["doc"] in q)
            out[qid] = dict(tier="silver", ndcg=ndcg_at(gs, list(q.values())), mrr=mrr_of(gs), r5=recall_at(gs, list(q.values()), 5),
                            r10=recall_at(gs, list(q.values()), 10), judged=seen / max(1, min(10, len(docs))))
    return out


def mean(xs):
    xs = [x for x in xs if x is not None]
    return sum(xs) / len(xs) if xs else None


def bootstrap_ci(diffs, n=5000, seed=1, alpha=0.05):
    rng = random.Random(seed)
    m = len(diffs)
    if m == 0:
        return None
    means = sorted(sum(diffs[rng.randrange(m)] for _ in range(m)) / m for _ in range(n))
    return means[int(n * alpha / 2)], means[int(n * (1 - alpha / 2)) - 1]


def randomization_p(diffs, n=10000, seed=1):
    """Paired randomization (sign-flip) test, two-sided, on per-query differences."""
    m = len(diffs)
    if m == 0 or all(d == 0 for d in diffs):
        return 1.0
    obs = abs(sum(diffs))
    rng = random.Random(seed)
    ge = 0
    for _ in range(n):
        s = sum(d if rng.random() < 0.5 else -d for d in diffs)
        ge += abs(s) >= obs - 1e-12
    return (ge + 1) / (n + 1)


def paired(ma, mb, metric="ndcg", tier=None, only=None):
    qs = [q for q in ma if q in mb and (tier is None or ma[q]["tier"] == tier) and ma[q].get(metric) is not None and mb[q].get(metric) is not None
          and (only is None or q in only)]
    diffs = [mb[q][metric] - ma[q][metric] for q in qs]
    return dict(n=len(qs), a=mean([ma[q][metric] for q in qs]), b=mean([mb[q][metric] for q in qs]),
                delta=mean(diffs), ci=bootstrap_ci(diffs), p=randomization_p(diffs),
                better=sum(d > 1e-12 for d in diffs), worse=sum(d < -1e-12 for d in diffs))


def verdict(gold, silver, gold_drops):
    """A win needs gold evidence (hand-made cases + confirmed misses): a significant gold gain and no gold row dropped.
    A significant silver gain on its own is 'silver-only' and is never reported as a win."""
    if gold_drops or (gold["n"] and gold["delta"] is not None and gold["p"] < 0.05 and gold["delta"] < 0):
        return "REGRESSION"
    if gold["n"] and gold["delta"] and gold["delta"] > 0 and gold["p"] < 0.05:
        return "WIN (gold)"
    if silver["n"] and silver["delta"] and silver["p"] < 0.05 and silver["ci"] and silver["ci"][0] > 0:
        return "SILVER-ONLY (suggestive, not a win)"
    if silver["n"] and silver["delta"] and silver["p"] < 0.05 and silver["delta"] < 0:
        return "SILVER REGRESSION (investigate)"
    return "NO DETECTABLE DIFFERENCE"


# ------------------------------------------------------------------ calibration (judge models against each other and the human)
def pick_calibration(pools, n_pairs=100, seed=SEED, per_query=8):
    """~n_pairs (qid, doc) pairs that every judge model grades: whole queries (so nDCG can be recomputed), chosen stratified by
    query kind in seeded order, C-set queries excluded, and per query the docs both `main` and `bm25` ranked high (<= per_query,
    best-ranked first). -> [{"qid","doc"}]."""
    by = collections.defaultdict(list)
    for p in pools:
        if p["split"] != "C":
            by[p["kind"]].append(p)
    for k in by:
        by[k].sort(key=lambda p: sha(f"calib|{seed}|{p['qid']}"))
    order = []
    kinds = sorted(by, key=lambda k: (-len(by[k]), k))
    while any(by[k] for k in kinds):
        for k in kinds:
            if by[k]:
                order.append(by[k].pop(0))
    out = []
    for p in order:
        if len(out) >= n_pairs:
            break
        docs = sorted(p["docs"], key=lambda d: (min((d["sys"].get(s, 99) for s in ("main", "bm25")), default=99), d["doc"]))
        out += [dict(qid=p["qid"], doc=d["doc"]) for d in docs[:per_query]]
    return out[:n_pairs]


def calib_nswap(runs, qrels_by_model):
    """runs {label: run json}; qrels_by_model {model: {qid: {doc: grade}}} over the calibration pairs only.
    -> {model: {label: mean nDCG@10}} (each run's lists scored against that model's grades, calibration queries only)."""
    out = {}
    for model, qr in qrels_by_model.items():
        out[model] = {}
        for label, run in runs.items():
            vals = []
            for qid, g in qr.items():
                docs = (run["runs"].get(qid) or [])[:10]
                vals.append(ndcg_at([g.get(d["doc"], 0) for d in docs], list(g.values())))
            out[model][label] = mean(vals)
    return out


# ------------------------------------------------------------------ human spot-check
HTML_TEMPLATE = os.path.join(ROOT, "tools", "lit_eval2_spotcheck.html")
RUBRIC_SHORT = ("<ul><li><b>3</b> the answer: exactly what the query is looking for</li>"
                "<li><b>2</b> relevant: clearly about it and useful for it</li>"
                "<li><b>1</b> related: same area, would not end the search</li>"
                "<li><b>0</b> not relevant (same words, different subject)</li></ul>"
                "<p>Topic only: not whether the claim is right or the author trustworthy.</p>")


def build_spotcheck(items, rubric_html, out_path, title="Search spot-check"):
    tpl = pathlib.Path(HTML_TEMPLATE).read_text(encoding="utf-8")
    data = json.dumps(items, ensure_ascii=False).replace("</", "<\\/")
    page = tpl.replace("/*DATA*/[]", data).replace("<!--RUBRIC-->", rubric_html).replace("<!--TITLE-->", html.escape(title))
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    pathlib.Path(out_path).write_text(page, encoding="utf-8")
    return out_path


def sample_for_spotcheck(rows, n=50, seed=SEED, first=()):
    """n pairs [{"qid","doc","grade"}], `first` (calibration pairs) taken first, the rest balanced over the consensus grades
    (a 0-heavy pool would teach nothing); C-set queries excluded. Shuffled so grades and queries are not in blocks."""
    firstset = {(r["qid"], r["doc"]) for r in first}
    byg = collections.defaultdict(list)
    for r in rows:
        if r.get("split") != "C" and (r["qid"], r["doc"]) not in firstset:
            byg[r["grade"]].append(r)
    for g in byg:
        byg[g].sort(key=lambda r: sha(f"{seed}|{r['qid']}|{r['doc']}"))
    pick = [dict(qid=a["qid"], doc=a["doc"]) for a in first][:n]
    room = n - len(pick)
    quota = {3: room // 5, 2: room // 4, 1: room // 4}
    quota[0] = room - sum(quota.values())
    for g in (3, 2, 1, 0):
        pick += [dict(qid=r["qid"], doc=r["doc"]) for r in byg[g][:quota[g]]]
    have = {(r["qid"], r["doc"]) for r in pick}
    pick += [dict(qid=r["qid"], doc=r["doc"]) for g in (3, 2, 1, 0) for r in byg[g][quota[g]:] if (r["qid"], r["doc"]) not in have][:max(0, n - len(pick))]
    pick.sort(key=lambda r: sha(f"order|{seed}|{r['qid']}|{r['doc']}"))
    return pick[:n]


# ------------------------------------------------------------------ commands
def load_gold(path_extra=None):
    """Gold tier: hand-made lit_queries.jsonl rows of scope local/corpus with plain `expect` (no filters/args), plus
    tests/eval/v2/gold_misses.jsonl (mined misses confirmed by a human: {"query","expect",...})."""
    out = {}
    for q in lit_eval.load_queries(os.path.join(ROOT, "tests", "eval", "lit_queries.jsonl")):
        if q["source_scope"] in ("local", "corpus") and q["expect"] and not q.get("args") and not any(
                q.get(k) for k in ("all_match", "max_count", "no_flag", "avoid", "private")):
            out["g" + sha(q["source_scope"] + "|" + q["query"])[:8]] = dict(query=q["query"], scope=q["source_scope"], expect=q["expect"], origin="lit_queries")
    for q in read_jsonl(path_extra or os.path.join(V2, "gold_misses.jsonl")):
        out["g" + sha("local|" + q["query"])[:8]] = dict(query=q["query"], scope="local", expect=q["expect"], origin="mined")
    return out


def load_qrels(path=None):
    q = collections.defaultdict(dict)
    for r in read_jsonl(path or os.path.join(V2, "qrels.jsonl")):
        q[r["qid"]][r["doc"]] = r["grade"]
    return q


def git_commit():
    try:
        return subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True, timeout=30).stdout.strip()
    except OSError:
        return ""


def _eval_queries():
    return [q["query"] for q in lit_eval.load_queries(os.path.join(ROOT, "tests", "eval", "lit_queries.jsonl"))]


def index_vocab(db=None):
    """(author surnames, title token sets of works) from the main unified index, read-only."""
    import sqlite3
    sys.path.insert(0, ROOT)
    from principia import unified
    con = sqlite3.connect(f"file:{db or unified.db_path()}?mode=ro", uri=True)
    authors, titles = set(), []
    for t, au in con.execute("SELECT title, authors FROM records WHERE kind='work' AND source='corpus'"):
        titles.append(frozenset(toks(t or "")))
        for name in json.loads(au or "[]"):
            p = re.findall(r"[^\W\d_]+", name)
            if p:
                authors.add(p[-1].casefold())
    con.close()
    authors -= {"a", "the", "of"}
    return authors, [t for t in titles if len(t) >= 3]


def cmd_sample(a):
    rows = read_jsonl(a.log)
    kept, drops = clean_log(rows, _eval_queries())
    authors = titles = None
    if not a.no_index:
        authors, titles = index_vocab(a.db)
    qs = build_queries(kept, authors, titles)
    smp = stratified_sample(qs, a.n, a.seed)
    out = [{k: v for k, v in q.items() if k != "n"} | {"count": q["n"]} for q in smp]
    write_jsonl(a.out, out)
    print(f"log rows {len(rows)}; dropped {drops}; kept {len(kept)} rows, {len(qs)} distinct queries")
    print("candidates by kind:", dict(collections.Counter(q["kind"] for q in qs)))
    print(f"sample {len(out)}: kinds {dict(collections.Counter(q['kind'] for q in out))}")
    print("  source groups", dict(collections.Counter(q["sgroup"] for q in out)), " splits", dict(collections.Counter(q["split"] for q in out)))
    print("wrote", a.out)
    return 0


def cmd_mine(a):
    kept, _ = clean_log(read_jsonl(a.log), _eval_queries())
    pairs = mine_pairs(kept, a.window, a.min_overlap)
    s = Searcher(a.db)
    for p in pairs:
        h1, h2 = s.search("main", p["q1"], 10), s.search("main", p["q2"], 10)
        k1 = {doc_key(h) for h in h1}
        p["q1_top"] = [h.get("title", "")[:90] for h in h1[:3]]
        p["q2_top"] = [h.get("title", "")[:90] for h in h2[:3]]
        p["q2_new_in_top3"] = [h.get("title", "")[:90] for h in h2[:3] if doc_key(h) not in k1]
        p["q2_top1_new"] = bool(h2) and doc_key(h2[0]) not in k1
        # strong: a close rewording (not a topic shift) whose best answer the first query did not return at all
        p["strong"] = bool(p["q2_top1_new"] and p["overlap"] >= 0.5)
    pairs.sort(key=lambda p: (-p["strong"], -bool(p["q2_new_in_top3"]), -p["overlap"], p["dt"]))
    write_jsonl(a.out, pairs)
    print(f"{len(pairs)} reformulation pairs; {sum(1 for p in pairs if p['strong'])} strong (close rewording whose top answer was not in the first "
          f"query's top 10), {sum(1 for p in pairs if p['q2_new_in_top3'])} with something new in the second query's top 3; wrote {a.out}")
    return 0


def sample_rows(path=None):
    return read_jsonl(path or os.path.join(V2, "sample.jsonl"))


def cmd_pool(a):
    s = Searcher(a.db)
    out = []
    for q in sample_rows(a.sample):
        docs = pool_query(s.search, q["query"])
        out.append(dict(qid=q["qid"], query=q["query"], split=q["split"], kind=q["kind"],
                        docs=[dict(doc=d, rep=v["rep"], sys=v["sys"]) for d, v in sorted(docs.items())]))
    write_jsonl(a.out, out)
    n = sum(len(p["docs"]) for p in out)
    sysn = collections.Counter(sy for p in out for d in p["docs"] for sy in d["sys"])
    uniq = collections.Counter(next(iter(d["sys"])) for p in out for d in p["docs"] if len(d["sys"]) == 1)
    print(f"{len(out)} queries, {n} pairs to judge (mean {n / max(1, len(out)):.1f}/query)")
    print("pool contributions", dict(sysn), " found by that system alone:", dict(uniq))
    return 0


def fetch_records(db, reps):
    import sqlite3
    sys.path.insert(0, ROOT)
    from principia import unified
    con = sqlite3.connect(f"file:{db or unified.db_path()}?mode=ro", uri=True)
    con.row_factory = sqlite3.Row
    out = {}
    reps = list(reps)
    for i in range(0, len(reps), 800):
        part = reps[i:i + 800]
        for r in con.execute(f"SELECT id, title, text, kind, subkind, source, year, authors, ids, parent FROM records WHERE id IN ({','.join('?' * len(part))})", part):
            out[r["id"]] = dict(r)
    con.close()
    return out


def write_batches(pools, db, out_dir, only=None):
    """Batches for every pool (or only the {qid: {doc}} pairs). -> (n batches, n items, chars)."""
    recs = fetch_records(db, {d["rep"] for p in pools for d in p["docs"]})
    os.makedirs(out_dir, exist_ok=True)
    chars = nitems = nb = 0
    for p in pools:
        items = []
        for d in p["docs"]:
            r = recs.get(d["rep"])
            if not r or (only is not None and d["doc"] not in only.get(p["qid"], ())):
                continue
            title = r["title"] or d["rep"]
            if r["kind"] == "statement" and r.get("parent") and r["parent"] in recs:
                title = f"{title} (in: {recs[r['parent']]['title']})"
            items.append(dict(doc=d["doc"], id=d["rep"], ids=json.loads(r["ids"] or "{}"), title=title, text=r["text"], kind=f"{r['kind']}/{r['subkind']}", source=r["source"], year=r["year"],
                              authors=json.loads(r["authors"] or "[]")))
        if not items:
            continue
        b = make_batch(p["qid"], p["query"], p["kind"], items)
        json.dump(b, open(os.path.join(out_dir, p["qid"] + ".json"), "w"), ensure_ascii=False, indent=1)
        chars += len(json.dumps(b))
        nitems += len(items)
        nb += 1
    return nb, nitems, chars


def cmd_batches(a):
    pools = read_jsonl(a.pools)
    if a.kinds:
        pools = [p for p in pools if p["kind"] in a.kinds.split(",")]
    nb, ni, ch = write_batches(pools, a.db, a.out)
    print(f"{nb} batches, {ni} items, ~{ch // 4} input tokens per judge pass (one subagent call per batch) -> {a.out}")
    print("batches hold paper abstracts and note text: local only, never commit or post them")
    return 0


def cmd_calibrate(a):
    pools = read_jsonl(a.pools)
    pairs = pick_calibration(pools, a.n, a.seed)
    write_jsonl(a.pairs, pairs)
    only = collections.defaultdict(set)
    for p in pairs:
        only[p["qid"]].add(p["doc"])
    nb, ni, ch = write_batches(pools, a.db, a.out, only)
    print(f"calibration: {ni} pairs over {nb} queries -> {a.out} (pairs list {a.pairs})")
    print("every judge model (haiku, sonnet, opus) grades ALL of these, output to log/lit_eval2/judgments_calib/<judge-id>/<qid>.json;"
          f" ~{ch // 4} input tokens per model")
    return 0


def judgments(jdir):
    """{judge: {qid: output}} from <jdir>/<judge>/<qid>.json."""
    out = collections.defaultdict(dict)
    if os.path.isdir(jdir):
        for judge in sorted(os.listdir(jdir)):
            d = os.path.join(jdir, judge)
            if os.path.isdir(d):
                for f in sorted(os.listdir(d)):
                    if f.endswith(".json"):
                        try:
                            out[judge][f[:-5]] = json.loads(pathlib.Path(os.path.join(d, f)).read_text())
                        except ValueError:
                            out[judge][f[:-5]] = None
    return out


def judge_model(judge):
    """'haiku-a' -> 'haiku' (the model family; judge ids are <model>-<letter>)."""
    return judge.rsplit("-", 1)[0] if re.search(r"-[a-z0-9]$", judge) else judge


def cmd_validate(a):
    bad = 0
    for jd, bd in ((a.judgments, a.batches), (a.calib_judgments, a.calib_batches)):
        for judge, per in judgments(jd).items():
            for qid, o in per.items():
                bp = os.path.join(bd, qid + ".json")
                probs = ["no such batch"] if not os.path.isfile(bp) else validate_judgement(json.loads(pathlib.Path(bp).read_text()), o, partial=judge == a.adjudicator)
                if probs:
                    bad += 1
                    print(f"BAD {judge}/{qid}: {'; '.join(probs)}")
    print("all judge files valid" if not bad else f"{bad} invalid files")
    return 1 if bad else 0


def cmd_collect(a):
    pools = {p["qid"]: p for p in read_jsonl(a.pools)}
    js = judgments(a.judgments)
    adjd = js.pop(a.adjudicator, {})
    rej = js.pop(a.rejudge, {}) if a.rejudge else {}  # authoritative single-judge grades (id lookups judged with record ids visible)
    rows, unresolved, today = [], 0, datetime.date.today().isoformat()
    for qid, p in sorted(pools.items()):
        bp = os.path.join(a.batches, qid + ".json")
        if not os.path.isfile(bp):
            continue
        batch = json.loads(pathlib.Path(bp).read_text())
        lab = {item_label(qid, d["doc"]): d["doc"] for d in p["docs"]}
        per = {j: o["grades"] for j, d in js.items() if (o := d.get(qid)) and not validate_judgement(batch, o)}
        adj = (adjd.get(qid) or {}).get("grades", {})
        ro = rej.get(qid)
        if ro and not validate_judgement(batch, ro):
            per, adj = {a.rejudge: ro["grades"]}, {}
        for item, doc in lab.items():
            g = {j: gr[item] for j, gr in per.items() if item in gr}
            if len(g) < (1 if ro and a.rejudge in per else a.min_judges):
                continue
            c = consensus(g, adj.get(item))
            if c is None:
                unresolved += 1
                continue
            rows.append(dict(qid=qid, doc=doc, grade=c, judges=g, adj=adj.get(item), split=p["split"], tier="silver", date=today))
    write_jsonl(a.out, rows)
    print(f"{len(rows)} qrels over {len({r['qid'] for r in rows})} queries; {unresolved} unresolved disagreements (need adjudication)")
    return 0


def cmd_adjudicate(a):
    """Batches with only the items two judges disagree on by 2+ (for the stronger adjudicator; labels unchanged)."""
    js = judgments(a.judgments)
    js.pop(a.adjudicator, None)
    os.makedirs(a.out, exist_ok=True)
    n = 0
    for fn in sorted(os.listdir(a.batches)):
        qid = fn[:-5]
        batch = json.loads(pathlib.Path(os.path.join(a.batches, fn)).read_text())
        per = [d[qid]["grades"] for d in js.values() if d.get(qid) and not validate_judgement(batch, d[qid])]
        dis = {it["item"] for it in batch["items"] if len(per) >= 2 and max(p[it["item"]] for p in per) - min(p[it["item"]] for p in per) >= 2}
        if dis:
            sub = dict(batch, items=[i for i in batch["items"] if i["item"] in dis])
            sub["output_format"] = dict(batch_output_format(qid, sub["items"]), judge="adjudicator")
            pathlib.Path(os.path.join(a.out, fn)).write_text(json.dumps(sub, ensure_ascii=False, indent=1))
            n += len(dis)
    print(f"{n} disputed items -> {a.out}")
    return 0


def cmd_kappa(a):
    js = judgments(a.judgments)
    names = sorted(js)
    for i, x in enumerate(names):
        for y in names[i + 1:]:
            ga, gb = [], []
            for qid in set(js[x]) & set(js[y]):
                ox, oy = js[x][qid], js[y][qid]
                if ox and oy:
                    for k in set(ox.get("grades", {})) & set(oy.get("grades", {})):
                        ga.append(ox["grades"][k])
                        gb.append(oy["grades"][k])
            exact = sum(p == q for p, q in zip(ga, gb)) / max(1, len(ga))
            print(f"{x} vs {y}: n={len(ga)} weighted kappa={weighted_kappa(ga, gb)} exact agreement={exact:.2f}")
    if len(names) < 2:
        print("need at least two judges")
    return 0


def calib_grades(calib_judgments, pools):
    """{judge: {(qid, doc): grade}} over the calibration batches (labels mapped back to docs)."""
    lab = {(p["qid"], item_label(p["qid"], d["doc"])): d["doc"] for p in pools for d in p["docs"]}
    out = {}
    for judge, per in judgments(calib_judgments).items():
        g = {}
        for qid, o in per.items():
            for item, v in ((o or {}).get("grades") or {}).items():
                if (qid, item) in lab and v in GRADES:
                    g[(qid, lab[(qid, item)])] = v
        out[judge] = g
    return out


def human_grades(path):
    return {(g["qid"], g["doc"]): g["grade"] for g in json.loads(pathlib.Path(path).read_text())["grades"] if g.get("grade") is not None}


def cmd_calib_report(a):
    pools = read_jsonl(a.pools)
    cg = calib_grades(a.calib_judgments, pools)
    names = sorted(cg)
    if not names:
        print("no calibration judgments yet (log/lit_eval2/judgments_calib/<judge-id>/<qid>.json)")
        return 0
    print("judges:", ", ".join(f"{j} ({len(cg[j])} pairs)" for j in names))
    for i, x in enumerate(names):
        for y in names[i + 1:]:
            ks = sorted(set(cg[x]) & set(cg[y]))
            xs, ys = [cg[x][k] for k in ks], [cg[y][k] for k in ks]
            print(f"  {x} vs {y}: n={len(ks)} weighted kappa {weighted_kappa(xs, ys)} exact {sum(p == q for p, q in zip(xs, ys)) / max(1, len(ks)):.2f}"
                  f" mean grade {mean(xs):.2f} vs {mean(ys):.2f}")
    if a.human and os.path.isfile(a.human):
        h = human_grades(a.human)
        for j in names:
            ks = sorted(set(cg[j]) & set(h))
            if ks:
                print(f"  human vs {j}: n={len(ks)} weighted kappa {weighted_kappa([h[k] for k in ks], [cg[j][k] for k in ks])}")
    # swap analysis: calibration queries only, each model's grades as the qrels, every run file scored against each
    runs = {}
    for r in a.runs or []:
        o = json.loads(pathlib.Path(r).read_text())
        runs[o["label"]] = o
    if runs:
        qr = {j: collections.defaultdict(dict) for j in names}
        for j in names:
            for (qid, doc), g in cg[j].items():
                qr[j][qid][doc] = g
        tab = calib_nswap(runs, qr)
        print("nDCG@10 on the calibration queries (their calibration pairs only; a 0 for everything else), per judge model:")
        for j in names:
            print("  " + f"{j:14}" + "  ".join(f"{lab}={fmt(v)}" for lab, v in tab[j].items()))
        base = names[0]
        for j in names[1:]:
            ranks = [sorted(tab[m], key=lambda l: -(tab[m][l] or 0)) for m in (base, j)]
            print(f"  swap {base} -> {j}: system order {'unchanged' if ranks[0] == ranks[1] else 'CHANGED'} ({' > '.join(ranks[0])} vs {' > '.join(ranks[1])});"
                  f" max |delta nDCG| {max(abs((tab[base][l] or 0) - (tab[j][l] or 0)) for l in runs):.3f}")
    return 0


def run_system(a):
    s = Searcher(a.db)
    runs, qs = {}, {}
    for q in sample_rows(a.sample):
        qs[q["qid"]] = dict(query=q["query"], split=q["split"], kind=q["kind"], scope="local")
    gold = load_gold()
    for qid, g in gold.items():
        qs[qid] = dict(query=g["query"], split=lit_eval.half_of(g["query"]), kind="gold", scope=g["scope"])
    for qid, q in qs.items():
        hits = s.corpus_scope(q["query"], 10) if q["scope"] == "corpus" else s.search(a.system, q["query"], 10)
        runs[qid] = [dict(doc=doc_key(h), ident=ident_of(h)) for h in hits[:10]]
    obj = dict(label=a.label or a.system, system=a.system, commit=git_commit(), date=datetime.date.today().isoformat(), queries=qs, runs=runs)
    json.dump(obj, open(a.out, "w"), ensure_ascii=False)
    print(f"{len(runs)} queries ({sum(1 for q in qs if q in gold)} gold) -> {a.out}")
    return 0


def metrics_of(path, qrels=None, gold=None):
    if isinstance(qrels, str):
        qrels = load_qrels(qrels)
    run = json.load(open(path))
    pq = per_query_metrics(run["runs"], qrels if qrels is not None else load_qrels(), gold if gold is not None else load_gold())
    for q, m in pq.items():
        m["split"] = run["queries"][q]["split"]
        m["kind"] = run["queries"][q]["kind"]
    return run, pq


def summarize_metrics(pq, tier, split=None):
    rows = [m for m in pq.values() if m["tier"] == tier and (split is None or m["split"] == split)]
    if not rows:
        return None
    return dict(n=len(rows), ndcg10=mean([m["ndcg"] for m in rows]), mrr=mean([m["mrr"] for m in rows]), r5=mean([m["r5"] for m in rows]),
                r10=mean([m["r10"] for m in rows]), judged10=mean([m["judged"] for m in rows]))


def fmt(x):
    return "  -  " if x is None else f"{x:.3f}"


def cmd_report(a):
    run, pq = metrics_of(a.run, a.qrels)
    print(f"{run['label']} @ {run['commit']} ({run['date']})")
    print(f"{'tier/split':14} {'n':>4} {'nDCG@10':>8} {'MRR':>6} {'R@5':>6} {'R@10':>6} {'judged@10':>9}")
    for tier, splits in (("gold", (None,)), ("silver", (None, "A", "B", "C"))):
        for sp in splits:
            s = summarize_metrics(pq, tier, sp)
            if s:
                print(f"{tier + ('/' + sp if sp else ''):14} {s['n']:4d} {fmt(s['ndcg10']):>8} {fmt(s['mrr']):>6} {fmt(s['r5']):>6} {fmt(s['r10']):>6} {fmt(s['judged10']):>9}")
    if not any(m["tier"] == "silver" for m in pq.values()):
        print("(no silver qrels yet: judge the batches, then `collect`)")
    return 0


def cmd_compare(a):
    ra, pa = metrics_of(a.a, a.qrels)
    rb, pb = metrics_of(a.b, a.qrels)
    print(f"A = {ra['label']} @ {ra['commit']}   B = {rb['label']} @ {rb['commit']}   (delta = B - A)")
    res = {}
    for tier in ("gold", "silver"):
        for metric in ("ndcg", "mrr"):
            r = paired(pa, pb, metric, tier)
            res[tier, metric] = r
            if r["n"]:
                ci = f"[{r['ci'][0]:+.3f}, {r['ci'][1]:+.3f}]" if r["ci"] else ""
                print(f"{tier:7} {metric:5} n={r['n']:3d} A={fmt(r['a'])} B={fmt(r['b'])} delta={r['delta']:+.3f} 95% CI {ci} p={r['p']:.4f}  better {r['better']} worse {r['worse']}")
    c_ids = {q for q, m in pa.items() if m.get("split") == "C"}
    cr = paired(pa, pb, "ndcg", "silver", only=c_ids)
    if cr["n"]:
        print(f"C set (aggregate only, never per query): n={cr['n']} delta={cr['delta']:+.3f} p={cr['p']:.4f}")
    drops = [q for q, m in pa.items() if m["tier"] == "gold" and q in pb and m["rank"] and (not pb[q]["rank"] or pb[q]["rank"] > m["rank"])]
    if drops:
        print(f"gold rows that dropped: {len(drops)}")
        for q in drops[:20]:
            print(f"  {ra['queries'][q]['query'][:70]!r}: rank {pa[q]['rank']} -> {pb[q]['rank'] or 'miss'}")
    v = verdict(res["gold", "ndcg"], res["silver", "ndcg"], drops)
    print("VERDICT:", v)
    if a.per_query:
        for tier in ("gold", "silver"):
            for q in sorted(set(pa) & set(pb)):
                if pa[q]["tier"] == tier and pa[q]["split"] != "C" and abs((pb[q]["ndcg"] or 0) - (pa[q]["ndcg"] or 0)) > 1e-9:
                    print(f"  {tier} {q} {ra['queries'][q]['query'][:60]!r}: {fmt(pa[q]['ndcg'])} -> {fmt(pb[q]['ndcg'])}")
    return 1 if v.startswith("REGRESSION") else 0


def batch_items(batches_dir, pools):
    """{(qid, doc): item dict + query} for every batch file in a directory."""
    out = {}
    pm = {p["qid"]: p for p in pools}
    if not os.path.isdir(batches_dir):
        return out
    for fn in os.listdir(batches_dir):
        b = json.load(open(os.path.join(batches_dir, fn)))
        lab = {item_label(b["qid"], d["doc"]): d["doc"] for d in pm[b["qid"]]["docs"]}
        for it in b["items"]:
            out[(b["qid"], lab[it["item"]])] = dict(it, query=b["query"])
    return out


def cmd_spotcheck(a):
    pools = read_jsonl(a.pools)
    items = batch_items(a.batches, pools)
    split = {p["qid"]: p["split"] for p in pools}
    qrels = [r for r in read_jsonl(a.qrels) if r.get("judges") and (r["qid"], r["doc"]) in items]
    if not qrels:  # grading can start before any judge ran: the page never shows model grades anyway
        qrels = [dict(qid=q, doc=d, grade=0, split=split[q]) for q, d in sorted(items)]
    calib = [p for p in read_jsonl(a.calib_pairs) if (p["qid"], p["doc"]) in items]
    pick = sample_for_spotcheck(qrels, a.n, a.seed, first=calib[:a.n // 2])
    data = [dict(qid=r["qid"], doc=r["doc"], **{k: items[(r["qid"], r["doc"])][k] for k in ("query", "title", "text", "kind", "source", "year", "authors")})
            for r in pick if (r["qid"], r["doc"]) in items]
    build_spotcheck(data, RUBRIC_SHORT, a.out)
    print(f"{len(data)} judged pairs ({len([1 for r in pick if (r['qid'], r['doc']) in {(c['qid'], c['doc']) for c in calib}])} from the calibration set) -> {a.out}; open it in a browser, it downloads spotcheck_grades.json")
    return 0


def cmd_spotcheck_score(a):
    human = json.load(open(a.human))["grades"]
    q = {(r["qid"], r["doc"]): r for r in read_jsonl(a.qrels)}
    pools = read_jsonl(a.pools)
    cg = calib_grades(a.calib_judgments, pools)
    h, c = [], []
    per_judge = collections.defaultdict(lambda: ([], []))
    conf = collections.Counter()
    for g in human:
        key = (g["qid"], g["doc"])
        if g.get("grade") is None:
            continue
        for j, grades in cg.items():
            if key in grades:
                per_judge[j][0].append(g["grade"])
                per_judge[j][1].append(grades[key])
        r = q.get(key)
        if r is None:
            continue
        h.append(g["grade"])
        c.append(r["grade"])
        conf[(g["grade"], r["grade"])] += 1
        for j, jg in r["judges"].items():
            per_judge[j][0].append(g["grade"])
            per_judge[j][1].append(jg)
    print(f"{len(h)} graded pairs with a consensus; human vs consensus: weighted kappa {weighted_kappa(h, c)}, exact {sum(x == y for x, y in zip(h, c)) / max(1, len(h)):.2f}, "
          f"within 1: {sum(abs(x - y) <= 1 for x, y in zip(h, c)) / max(1, len(h)):.2f}")
    for j, (x, y) in sorted(per_judge.items()):
        print(f"  human vs {j}: n={len(x)} weighted kappa {weighted_kappa(x, y)} exact {sum(p == r for p, r in zip(x, y)) / max(1, len(x)):.2f}")
    print("confusion (rows human, cols consensus):")
    for i in GRADES:
        print("  ", i, [conf[(i, j)] for j in GRADES])
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0], formatter_class=argparse.RawDescriptionHelpFormatter,
                                 epilog="\n".join(__doc__.split("\n")[2:]))
    sub = ap.add_subparsers(dest="cmd", required=True)

    def add(name, fn):
        p = sub.add_parser(name)
        p.set_defaults(fn=fn)
        return p
    smp, pools = os.path.join(V2, "sample.jsonl"), os.path.join(V2, "pools.jsonl")
    jd, bd = os.path.join(LOCAL_DIR, "judgments"), os.path.join(LOCAL_DIR, "batches")
    cjd, cbd = os.path.join(LOCAL_DIR, "judgments_calib"), os.path.join(LOCAL_DIR, "batches_calib")
    cpairs = os.path.join(V2, "calibration_pairs.jsonl")
    p = add("sample", cmd_sample)
    p.add_argument("--log", default=DEFAULT_LOG)
    p.add_argument("--n", type=int, default=300)
    p.add_argument("--seed", default=SEED)
    p.add_argument("--out", default=smp)
    p.add_argument("--db")
    p.add_argument("--no-index", action="store_true", help="skip the author/title vocabulary (classifier falls back to shape rules)")
    p = add("mine", cmd_mine)
    p.add_argument("--log", default=DEFAULT_LOG)
    p.add_argument("--window", type=int, default=180)
    p.add_argument("--min-overlap", type=float, default=0.34)
    p.add_argument("--db")
    p.add_argument("--out", default=os.path.join(LOCAL_DIR, "miss_candidates.jsonl"))
    p = add("pool", cmd_pool)
    p.add_argument("--sample", default=smp)
    p.add_argument("--db")
    p.add_argument("--out", default=pools)
    p = add("batches", cmd_batches)
    p.add_argument("--kinds", help="comma list of query kinds (default all), e.g. id,known_item")
    p.add_argument("--pools", default=pools)
    p.add_argument("--db")
    p.add_argument("--out", default=bd)
    p = add("calibrate", cmd_calibrate)
    p.add_argument("--pools", default=pools)
    p.add_argument("--db")
    p.add_argument("--n", type=int, default=100)
    p.add_argument("--seed", default=SEED)
    p.add_argument("--pairs", default=cpairs)
    p.add_argument("--out", default=cbd)
    p = add("validate", cmd_validate)
    p.add_argument("--adjudicator", default="adjudicator")
    p.add_argument("--judgments", default=jd)
    p.add_argument("--batches", default=bd)
    p.add_argument("--calib-judgments", default=cjd)
    p.add_argument("--calib-batches", default=cbd)
    p = add("collect", cmd_collect)
    p.add_argument("--judgments", default=jd)
    p.add_argument("--batches", default=bd)
    p.add_argument("--adjudicator", default="adjudicator")
    p.add_argument("--pools", default=pools)
    p.add_argument("--min-judges", type=int, default=2)
    p.add_argument("--rejudge", default="sonnet-r", help="judge id whose files replace the other judges' grades for the queries it covers ('' = off)")
    p.add_argument("--out", default=os.path.join(V2, "qrels.jsonl"))
    p = add("adjudicate", cmd_adjudicate)
    p.add_argument("--judgments", default=jd)
    p.add_argument("--batches", default=bd)
    p.add_argument("--adjudicator", default="adjudicator")
    p.add_argument("--out", default=os.path.join(LOCAL_DIR, "batches_adjudicate"))
    p = add("kappa", cmd_kappa)
    p.add_argument("--judgments", default=jd)
    p = add("calib-report", cmd_calib_report)
    p.add_argument("--calib-judgments", default=cjd)
    p.add_argument("--pools", default=pools)
    p.add_argument("--human", help="spotcheck_grades.json")
    p.add_argument("--runs", nargs="*", help="run files (e.g. main and bm25) to rescore under each judge model's grades")
    p = add("run", run_system)
    p.add_argument("--system", default="main", choices=Searcher.SYSTEMS)
    p.add_argument("--label")
    p.add_argument("--sample", default=smp)
    p.add_argument("--db")
    p.add_argument("--out", required=True)
    p = add("report", cmd_report)
    p.add_argument("run")
    p.add_argument("--qrels", help="qrels file (default tests/eval/v2/qrels.jsonl)")
    p = add("compare", cmd_compare)
    p.add_argument("a")
    p.add_argument("b")
    p.add_argument("--qrels", help="qrels file (default tests/eval/v2/qrels.jsonl)")
    p.add_argument("--per-query", action="store_true", help="list changed queries (never C-set queries)")
    p = add("spotcheck", cmd_spotcheck)
    p.add_argument("--qrels", default=os.path.join(V2, "qrels.jsonl"))
    p.add_argument("--batches", default=bd)
    p.add_argument("--pools", default=pools)
    p.add_argument("--calib-pairs", default=cpairs)
    p.add_argument("--n", type=int, default=50)
    p.add_argument("--seed", default=SEED)
    p.add_argument("--out", default=os.path.join(LOCAL_DIR, "spotcheck.html"))
    p = add("spotcheck-score", cmd_spotcheck_score)
    p.add_argument("human")
    p.add_argument("--qrels", default=os.path.join(V2, "qrels.jsonl"))
    p.add_argument("--pools", default=pools)
    p.add_argument("--calib-judgments", default=cjd)
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] == "--compare":  # `--compare A.json B.json` spelling
        argv[0] = "compare"
    a = ap.parse_args(argv)
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())
