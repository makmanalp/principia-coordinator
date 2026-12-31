#!/usr/bin/env python3
"""Offline eval of the prior-sweep scoring against hand judgements (backlog #338).

  .venv/bin/python tools/prior_eval.py [--judged FILE] [--cutoff 30] [--cache FILE] [--limit N] [--show-lost] [--json]
                                       [--out FILE] [--merge FILE ...] [--shard i/n] [--progress N]

Reads log/prior_sweep_judged.jsonl (latest verdict per note + paper; positives are same / related / special), re-ranks each
judged note from the local note cache (log/notes_cache; no network, no sweep) under two settings, and prints for each:
precision at the cutoff (judged pairs whose paper still scores >= cutoff), recall of the
judged positives, and the positives that fell below the cutoff (hard rule: list and justify each).
  before = the sweep as of 18 Dec (decimals of 3+ digits count, no boosts, a paper is damped after its 4th win);
  after  = principia.prior_sweep today (MIN_SIG 5, pin/statement boosts, repeat cap REPEAT_K with folding).
The sweep is replayed in judged-file order, so the repeat counts cover the judged notes only. `--cache FILE` keeps the raw
index rows per (text, min_sig) in a pickle, so re-tuning the boosts or the cap re-scores in seconds.
Long runs (the index queries are ~all the time): `--out FILE` appends one JSONL line per finished query as it goes and skips the
queries already in it (resume); a progress line goes to stderr every `--progress N` queries (done/total, elapsed, ETA).
`--shard i/n` computes only every query with hash%n == i (write each shard to its own --out, then run unsharded with
`--merge shard files...` for the same summary an unsharded run prints). Notes whose body is not in
the cache are skipped and counted. `headline` = rows not folded into a "+N more notes" line.
"""
import collections
import hashlib
import json
import os
import pickle
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

POSITIVE = ("same", "related", "special")


def load_judged(path):
    """Latest verdict per (note, paper link): {(note, link): row}, file order kept (later lines win)."""
    out = {}
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            if r.get("origin") == "paper_judge":  # feed gate verdicts (principia/feed_judge.py), not sweep hits
                continue
            out.pop((r["note"], r.get("link")), None)
            out[(r["note"], r.get("link"))] = r
    return out


def cached_text(nid, idx):
    from principia import notefetch
    slug = idx["notes"].get(nid)
    body = notefetch.cached_body(slug) if slug else None
    return notefetch.section(body, nid) if body else None


def score_notes(texts, ps, corpus, cfg, cache):
    """-> {note: (score, link, why, pin, folded)} after the sweep's per-note ranking, replayed in order with the repeat rule."""
    def prior_fn(t, n=8):
        once = bool(cfg.get("once"))
        k = (hashlib.sha1(t.encode()).hexdigest(), cfg["min_sig"] + ONCE_OFFSET * once)  # drop_numwords rides in the key
        if k not in cache:
            cache[k] = corpus.unified_prior(t, 8, lit_only=True, min_sig=cfg["min_sig"], **({"drop_numwords": True} if once else {}))
        rows, c, cl = cache[k]
        return rows[:n], c, cl

    wins, out = collections.Counter(), {}
    for nid, text in texts.items():
        pairs = ps.rank_pairs(text, prior_fn, True, True, boost=cfg["boost"])
        pin = ps.is_pin(text)
        res = {link: (sc, "; ".join(w[:1]) if isinstance(w, list) else w, False) for link, (sc, w, _p) in pairs.items()}
        if pairs:  # the sweep lists a note's top paper only, and counts its wins
            top = max(pairs, key=lambda k: pairs[k][0])
            sc, why, _p = pairs[top]
            if sc >= cfg["min_score"]:
                sc, why, folded = ps.apply_repeat(wins, top, sc, res[top][1], pin and cfg["boost"], k=cfg["k"], fold=cfg["fold"])
                res[top] = (sc, why, folded)
        out[nid] = res
    return out


CONFIGS = {
    "before": dict(min_sig=0, boost=False, k=4, fold=False, min_score=30.0),
    "after": dict(min_sig=None, boost=True, k=None, fold=True, min_score=30.0, once=True),
}


ONCE_OFFSET = 100  # key min_sig + 100: the same query scored with corpus.unified_prior(drop_numwords=True)


def _key(text, min_sig):
    return (hashlib.sha1(text.encode()).hexdigest(), min_sig)


class _Collect:
    """Stands in for `corpus` to list the index queries a scoring pass would make, without running them."""

    def __init__(self, found):
        self.found = found

    def unified_prior(self, text, n=8, lit_only=False, min_sig=0, drop_numwords=False):
        self.found.setdefault(_key(text, min_sig + ONCE_OFFSET * bool(drop_numwords)), text)
        return [], [], []


def discover(texts, ps, cfgs):
    """Ordered {(sha, min_sig): text}: every distinct index query both configs make (exact duplicates folded)."""
    found = {}
    for cfg in cfgs:
        score_notes(texts, ps, _Collect(found), cfg, {})
    return found


def load_rows(paths):
    """Cache entries from --out / --merge JSONL files; a truncated last line (killed run) is ignored."""
    cache = {}
    for p in paths:
        if not os.path.exists(p):
            continue
        with open(p) as f:
            for line in f:
                try:
                    r = json.loads(line)
                    cache[(r["k"][0], r["k"][1])] = tuple(r["v"])
                except (ValueError, KeyError, IndexError):
                    continue
    return cache


def parse_shard(spec):
    i, n = (int(x) for x in spec.split("/"))
    if not 0 <= i < n:
        raise ValueError(f"--shard {spec}: need 0 <= i < n")
    return i, n


def in_shard(key, shard):
    return shard is None or int(key[0][:8], 16) % shard[1] == shard[0]


def fill_cache(found, cache, corpus, out=None, shard=None, progress=10, log=None, clock=time.time):
    """Run the queries in `found` that are not cached and fall in this shard; append each to `out` as it finishes."""
    todo = [k for k in found if k not in cache and in_shard(k, shard)]
    mine = [k for k in found if in_shard(k, shard)]
    log = log or (lambda m: print(m, file=sys.stderr, flush=True))
    t0, base = clock(), len(mine) - len(todo)
    log(f"prior_eval: {len(found)} distinct queries, {len(mine)} in this shard, {base} already done, {len(todo)} to run")
    f = open(out, "a") if out else None
    try:
        for i, k in enumerate(todo, 1):
            t1 = clock()
            once = k[1] >= ONCE_OFFSET
            v = corpus.unified_prior(found[k], 8, lit_only=True, min_sig=k[1] - ONCE_OFFSET * once,
                                     **({"drop_numwords": True} if once else {}))
            cache[k] = v
            if f:
                f.write(json.dumps({"k": list(k), "v": v, "secs": round(clock() - t1, 2)}) + "\n")
                f.flush()
            if progress and (i % progress == 0 or i == len(todo)):
                el = clock() - t0
                log(f"prior_eval: {base + i}/{len(mine)} queries, {el:.0f}s elapsed, ETA {el / i * (len(todo) - i):.0f}s")
    finally:
        if f:
            f.close()
    return len(todo)


def metrics(judged, scored, cutoff):
    """Precision / recall over the judged pairs under one scoring."""
    pos = [k for k, r in judged.items() if r["verdict"] in POSITIVE and k[0] in scored]
    sur, head, lost, ranked = [], [], [], []
    for k, r in judged.items():
        if k[0] not in scored:
            continue
        sc, why, folded = scored[k[0]].get(k[1], (0.0, "paper not among the note's top 8 matches", False))
        ranked.append((sc, r["verdict"] in POSITIVE))
        if sc >= cutoff:
            sur.append(k)
            if not folded:
                head.append(k)
        elif r["verdict"] in POSITIVE:
            lost.append((k, sc, k[1], why))
    isp = lambda ks: sum(1 for k in ks if judged[k]["verdict"] in POSITIVE)  # noqa: E731
    return dict(judged=sum(1 for k in judged if k[0] in scored), positives=len(pos),
                surfaced=len(sur), surfaced_pos=isp(sur), precision=isp(sur) / max(1, len(sur)),
                recall=isp(sur) / max(1, len(pos)),
                headline=len(head), headline_pos=isp(head), headline_precision=isp(head) / max(1, len(head)),
                lost=lost, p_at={n: sum(p for _, p in sorted(ranked, key=lambda x: -x[0])[:n]) / n for n in (20, 40, 80)})


def recorded(judged, cutoff):
    """The scores recorded when the rows were judged (the sweep as it ran then)."""
    keys = [k for k, r in judged.items() if (r.get("score") or 0) >= cutoff]
    p = sum(1 for k in keys if judged[k]["verdict"] in POSITIVE)
    return len(keys), p


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[1])
    ap.add_argument("--judged")
    ap.add_argument("--cutoff", type=float, default=30.0)
    ap.add_argument("--cache")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--show-lost", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--out", help="append one JSONL line per finished query here; queries already in it are skipped (resume)")
    ap.add_argument("--merge", nargs="*", default=[], help="more JSONL files (e.g. shard outputs) to read results from")
    ap.add_argument("--shard", help="i/n: run only this share of the queries (needs --out; no summary is printed)")
    ap.add_argument("--progress", type=int, default=10, help="progress line to stderr every N queries (0 = off)")
    a = ap.parse_args(argv)
    from principia import corpus, notefetch, paths, prior_sweep as ps
    path = a.judged or str(paths.LOG / "prior_sweep_judged.jsonl")
    judged = load_judged(path)
    idx = notefetch.load_index()
    texts, missing = {}, 0
    for k in judged:
        if k[0] in texts:
            continue
        t = cached_text(k[0], idx)
        if t:
            texts[k[0]] = t
        else:
            missing += 1
        if a.limit and len(texts) >= a.limit:
            break
    cache = {}
    if a.cache and os.path.exists(a.cache):
        with open(a.cache, "rb") as f:
            cache = pickle.load(f)
    cfgs = {name: dict(cfg, min_score=a.cutoff, min_sig=ps.MIN_SIG if cfg["min_sig"] is None else cfg["min_sig"],
                       k=ps.REPEAT_K if cfg["k"] is None else cfg["k"]) for name, cfg in CONFIGS.items()}
    shard = parse_shard(a.shard) if a.shard else None
    if shard and not a.out:
        ap.error("--shard needs --out")
    cache.update(load_rows(([a.out] if a.out else []) + a.merge))
    fill_cache(discover(texts, ps, list(cfgs.values())), cache, corpus, a.out, shard, a.progress)
    if shard:
        print(f"shard {a.shard} done; merge with --merge {a.out} ...", file=sys.stderr)
        return 0
    res = {name: metrics(judged, score_notes(texts, ps, corpus, cfg, cache), a.cutoff) for name, cfg in cfgs.items()}
    if a.cache:
        with open(a.cache, "wb") as f:
            pickle.dump(cache, f)
    n_rec, p_rec = recorded(judged, a.cutoff)
    if a.json:
        print(json.dumps({k: {m: v for m, v in r.items() if m != "lost"} | {"lost": [(list(x[0]), x[1], x[2]) for x in r["lost"]]}
                          for k, r in res.items()}, indent=1))
        return 0
    print(f"{len(judged)} judged pairs ({sum(1 for r in judged.values() if r['verdict'] in POSITIVE)} positive); "
          f"{len(texts)} notes rescored, {missing} not in the note cache (skipped); cutoff {a.cutoff:g}")
    print(f"as recorded when judged: {n_rec} rows >= cutoff, {p_rec} positive = {p_rec / max(1, n_rec):.0%}")
    for name, m in res.items():
        print(f"{name:6}: surfaced {m['surfaced']:3} ({m['surfaced_pos']:2} positive) precision {m['precision']:.1%}; "
              f"recall {m['surfaced_pos']}/{m['positives']} = {m['recall']:.1%}; "
              f"headline {m['headline']} ({m['headline_pos']} pos) {m['headline_precision']:.1%}; "
              + " ".join(f"P@{n} {v:.0%}" for n, v in m["p_at"].items()))
    b, af = res["before"], res["after"]
    before_pos = {k for k in judged if judged[k]["verdict"] in POSITIVE}
    lost_after = {x[0] for x in af["lost"]} - {x[0] for x in b["lost"]}
    print(f"positives that fell below the cutoff: before {len(b['lost'])}, after {len(af['lost'])} "
          f"({len(lost_after)} newly lost; {len(before_pos)} positives in all)")
    if a.show_lost:
        for name in ("after",):
            for k, sc, link, why in res[name]["lost"]:
                j = judged[k]
                tag = "NEW" if k in lost_after else "old"
                print(f"  [{tag}] {k[0]} {j['verdict']:8} -> {j['paper'][:50]} | now {sc:.1f} top={link} | {why[:110]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
