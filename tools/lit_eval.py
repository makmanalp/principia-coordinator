#!/usr/bin/env python3
"""Search-quality eval: run tests/eval/lit_queries.jsonl through `./p lit <scope> --json` and score the rank of the first right answer.

  python3 -I tools/lit_eval.py [--scope corpus,local,aac,stacks] [--queries FILE] [--n 10] [--jobs 4] [--live] [--out FILE] [--show-misses] [--half A|B]
            [--check [--quick] [--tolerance K]] [--update-baseline]
  python3 -I tools/lit_eval.py --all-offline [--fusion rrf|fit|both] [--fixture FILE] [--all-queries FILE]   (`lit all` from recorded live answers)
  python3 -I tools/lit_eval.py --all-record [--fixture FILE]                                                  (records them: network, paced)

Each query line: {"query", "source_scope", "expect": [id or title substrings, case-insensitive], "note"} plus optional
fields: "why" (what it guards against), "group" (extra summary row), "args" (more `./p lit` arguments, e.g. ["--kind","statement"]),
"private" (needs local-only data such as notes and work memos; skipped with --public), "title_copy" (a sanity-floor query copied
from the title), "all_match" ({hit field: substring}: every hit must match, else a violation; then "expect" may be []),
"min_score" (number: the first right hit's `score` must reach it; for `prior` rows, the sweep's --min-score), "max_rank" (the first right hit must rank at most this), "no_flag" ({"flag": substring, "top": k}: no hit among the first k carries that red flag, e.g. "claims full proof"), "has_flag" (substring: the first right hit must carry that red flag, e.g. "nominally peer-reviewed"), "max_count" ({substring: k}: at most k hits whose identity holds it ("a|b": either), e.g. one merged hit per paper), "card" ([concept ids]: the concept card of the answer, `concepts` in the --json, must show every one; "no_card": none may show),
"max_score" ({substring: ceiling}: no hit whose identity holds the substring may score ceiling or more; for sweep false matches), "avoid" ([substrings]:
none may rank above the first right hit; with no "expect", none may appear in the first --n). A violated check scores rank 0. A hit is right when any expect
string occurs in the hit's identity fields (title, id, key, library_key, url, name, tag; never the snippet). Score per query = rank of the
first right hit (1-based) among the first --n hits; per scope: hit@1 / @5 / @10 and MRR. Offline scopes only unless --live
(offline = corpus, local, aac, stacks, cache, prior). Scope `prior` runs `./p prior <query> --json --no-refresh` (the query is
claim text or a note id) and scores its paper rows; with "target": "notes" it scores the project-notes rows instead. Writes log/lit_eval/<date>.json (per-query ranks, so two runs can be diffed).
Baseline (the "no eval row may drop" gate): each row has a stable id (`row_id`: scope + hash of query/args/target, not its position).
`--update-baseline` writes tests/eval/lit_baseline.json (id -> rank, 0 = miss, null = unmeasurable here) from a full offline run;
`--check` exits 1 listing every row that went pass -> miss or got worse by more than --tolerance, and prints improvements and rows
missing from the baseline. The full offline run takes ~3 min; `--check --quick` skips the slow `prior` scope. Rows that error
because local data is absent (a clean clone) are `unmeasured`, never failures. Offline only: nothing here touches the network.
`--json` shapes differ between sources today: the parser takes the first JSON value in stdout, accepts {"hits": [...]} or a bare list,
and counts a failed/unparseable run as a miss with an `error` field.
"""
import argparse
import datetime
import hashlib
import time
import io
import pathlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OFFLINE = {"corpus", "local", "aac", "stacks", "cache", "prior", "web"}  # web: Farmhand on a local build (./p farmhand)
IDENT = ("title", "id", "key", "library_key", "url", "name", "tag", "doi", "arxiv")


def half_of(query):
    """'A' (tuning) or 'B' (held out): a fixed split by the first byte of sha1(query)."""
    import hashlib
    return "A" if hashlib.sha1(query.encode()).digest()[0] % 2 == 0 else "B"


def load_queries(path):
    out = []
    for i, l in enumerate(io.StringIO(pathlib.Path(path).read_text(encoding="utf-8")), 1):
        l = l.strip()
        if l and not l.startswith("#"):
            q = json.loads(l)
            assert q.get("query") and q.get("source_scope") and (q.get("expect") or q.get("all_match") or q.get("max_count")
                                                                or q.get("avoid") or q.get("max_score") or q.get("no_flag") or q.get("card") or q.get("no_card")), f"{path}:{i}: need query, source_scope, expect"
            q.setdefault("expect", [])
            out.append(q)
    seen = {}
    for q in out:  # the same query asked twice with different expectations: later ones get #2, #3 (file order)
        i = row_id(q)
        seen[i] = seen.get(i, 0) + 1
        q["id"] = i if seen[i] == 1 else f"{i}#{seen[i]}"
    return out


def parse_hits(stdout, key="hits"):
    """First JSON value in stdout (progress lines may precede it) -> list of hit dicts, or None if there is none."""
    dec = json.JSONDecoder()
    for i, ch in enumerate(stdout):
        if ch in "[{" and (i == 0 or stdout[i - 1] == "\n"):
            try:
                v, _ = dec.raw_decode(stdout[i:])
            except ValueError:
                continue
            if isinstance(v, dict):
                v = v.get(key, v.get("results"))
            return [h for h in v if isinstance(h, dict)] if isinstance(v, list) else None
    return None


def parse_cards(stdout):
    """Concept ids on the card(s) of a `--json` answer (`concepts`), [] when there is none."""
    dec = json.JSONDecoder()
    for i, ch in enumerate(stdout):
        if ch == "{" and (i == 0 or stdout[i - 1] == "\n"):
            try:
                v, _ = dec.raw_decode(stdout[i:])
            except ValueError:
                continue
            return [c.get("id") for c in v.get("concepts") or []] if isinstance(v, dict) else []
    return []


def identity(hit):
    return " | ".join(str(hit[k]) for k in IDENT if hit.get(k)).lower()


def first_rank(hits, expect, n=10):
    """1-based rank of the first right hit within the first n, else 0."""
    ex = [e.lower() for e in expect]
    for r, h in enumerate(hits[:n], 1):
        t = identity(h)
        if any(e in t for e in ex):
            return r
    return 0


def row_id(q):
    """Stable id of a query row: `<scope>:<sha1 of query + args + target>`; independent of its position in the file."""
    key = json.dumps([q["query"], list(q.get("args") or []), q.get("target") or ""], ensure_ascii=False)
    return f"{q['source_scope']}:{hashlib.sha1(key.encode()).hexdigest()[:10]}"


def run_query(q, n, runner=None, cover=0):
    """Run one row. `cover` > n fetches that many hits once: ranks, checks and the baseline still use the first n; the extra
    depth only feeds `deep` (rank of the first right hit at any depth <= cover, ignoring the violation checks)."""
    t0 = time.time()
    r = _run_query(q, n, runner, max(cover, n))
    return dict(r, id=q.get("id") or row_id(q), secs=round(time.time() - t0, 2))


def _run_query(q, n, runner=None, fetch=None):
    fetch = fetch or n
    if q["source_scope"] == "prior":
        cmd = [os.path.join(ROOT, "p"), "prior", q["query"], "--json", "--no-refresh", "--n", str(fetch)]
    elif q["source_scope"] == "web":
        cmd = [os.path.join(ROOT, "p"), "farmhand", "search", q["query"], "--json", "--n", str(fetch)]
    else:
        cmd = [os.path.join(ROOT, "p"), "lit", q["source_scope"], q["query"], "--json", "--n", str(fetch)]
    cmd += list(q.get("args") or [])
    try:
        r = (runner or subprocess.run)(cmd, capture_output=True, text=True, timeout=180, cwd=ROOT)
        hits = parse_hits(r.stdout, "notes" if q.get("target") == "notes" else "hits")
    except Exception as e:  # noqa: BLE001
        return dict(q, rank=0, nhits=0, error=f"{type(e).__name__}: {e}"[:200])
    if hits is None:
        return dict(q, rank=0, nhits=0, error=("no JSON in output: " + (r.stdout or r.stderr)[:120]).replace("\n", " "))
    rank = first_rank(hits, q["expect"], n) if q["expect"] else (1 if hits else 0)
    bad = violation(q, hits[:n], rank, parse_cards(r.stdout) if q.get("card") or q.get("no_card") else None)
    deep = first_rank(hits, q["expect"], fetch) if q["expect"] else 0
    return dict(q, rank=0 if bad else rank, nhits=len(hits[:n]), nhits_deep=len(hits), deep=deep,
                top=[(h.get("title") or h.get("id") or "")[:70] for h in hits[:3]],
                top3=[dict(id=str(h.get("id") or h.get("key") or "")[:60], title=(h.get("title") or h.get("name") or "")[:70],
                           **({"score": h["score"]} if h.get("score") is not None else {})) for h in hits[:3]],
                **({"violation": bad} if bad else {}))


def violation(q, hits, rank, cards=None):
    """First broken optional check (all_match, max_count, avoid, card, no_card) of a query, or ''. `cards`: concept ids shown."""
    cards = cards or []
    for c in q.get("card") or []:
        if c not in cards:
            return f"concept card {c} not shown (cards: {cards})"
    for c in q.get("no_card") or []:
        if c in cards:
            return f"concept card {c} shown"
    for k, sub in (q.get("all_match") or {}).items():
        for h in hits:
            if sub.lower() not in str(h.get(k, "")).lower():
                return f"hit {h.get('id')} has {k}={h.get(k)!r}, not {sub!r}"
    for sub, k in (q.get("max_count") or {}).items():
        alts = sub.lower().split("|")  # "a|b": a hit holding either
        c = sum(1 for h in hits if any(x in identity(h) for x in alts))
        if c > k:
            return f"{c} hits match {sub!r} (max {k})"
    for sub, ceil in (q.get("max_score") or {}).items():  # {substring: ceiling}: no hit holding it scores that high (a sweep false match)
        for h in hits:
            if sub.lower() in identity(h) and float(h.get("score") or 0) >= float(ceil):
                return f"hit {str(h.get('title'))[:40]} scores {h.get('score')}, wanted under {ceil}"
    if rank and q.get("max_rank") and rank > q["max_rank"]:
        return f"right hit ranks {rank}, wanted at most {q['max_rank']}"
    if rank and q.get("min_score") is not None:
        sc = hits[rank - 1].get("score")
        if sc is None or float(sc) < float(q["min_score"]):
            return f"right hit scores {sc}, wanted at least {q['min_score']}"
    nf = q.get("no_flag")
    if nf:
        for r, h in enumerate(hits[:int(nf.get("top", 3))], 1):
            if any(nf["flag"].lower() in str(f).lower() for f in h.get("red_flags") or []):
                return f"hit {r} ({str(h.get('title'))[:40]}) is flagged {nf['flag']!r}"
    hf = q.get("has_flag")
    if hf and rank:
        flags = [str(f).lower() for f in hits[rank - 1].get("red_flags") or []]
        if not any(hf.lower() in f for f in flags):
            return f"right hit lacks the flag {hf!r} (has {flags})"
    for sub in q.get("avoid") or []:
        for r, h in enumerate(hits[:(rank - 1) if rank else len(hits)] if q.get("expect") else hits, 1):
            if sub.lower() in identity(h):
                return f"{sub!r} ranks {r}" + (f" above the right answer (rank {rank})" if rank else "")
    return ""


def baseline_entry(r):
    """What the baseline keeps per row: rank (0 = miss; None = could not be measured here, e.g. missing local data)."""
    return {"rank": None if r.get("error") else r["rank"], "scope": r["source_scope"], "query": r["query"][:90]}


def compare(results, baseline, tolerance=0):
    """Compare results with a baseline {id: {"rank": r}} -> dict(regressed, improved, new, unmeasured, skipped).
    A row regresses when it went pass -> miss, or its rank got worse by more than `tolerance`; it improves on the reverse.
    Rows whose current or baseline rank is None (error: data missing here) are `unmeasured`, never failures."""
    out = {k: [] for k in ("regressed", "improved", "new", "unmeasured")}
    seen = set()
    for r in results:
        i = r.get("id") or row_id(r)
        seen.add(i)
        b = baseline.get(i)
        new = None if r.get("error") else r["rank"]
        if b is None:
            out["new"].append((i, r["query"], new))
        elif new is None or b["rank"] is None:
            out["unmeasured"].append((i, r["query"], b["rank"], new))
        else:
            old = b["rank"]
            if old and (new == 0 or new > old + tolerance):
                out["regressed"].append((i, r["query"], old, new))
            elif (new and not old) or (old and new and new < old):
                out["improved"].append((i, r["query"], old, new))
    out["skipped"] = len(set(baseline) - seen)  # baseline rows not run now (subset run)
    return out


def pin_to_main():
    """Read the same tracked data as main when in a worktree (principia/paths.pin_to_main, #530); prints what it did."""
    try:
        sys.path.insert(0, ROOT)
        from principia import paths
    except ImportError:
        return
    for msg in paths.pin_to_main():
        print(f"eval data: {msg}", file=sys.stderr)


def data_fingerprint():
    """Resolved local-data paths a run reads (size, mtime, record counts): two evals that differ here are not comparable.
    [] when the principia package can't be imported. The data layer is principia/paths.py (REGISTRY)."""
    try:
        sys.path.insert(0, ROOT)
        from principia import paths
        return paths.data_fingerprint()
    except Exception:  # noqa: BLE001
        return []


def fingerprint_text(rows):
    out = ["data (what this run reads; docs/LIT-SEARCH.md 'Worktrees'):"]
    for r in rows:
        when = time.strftime("%m-%d %H:%M", time.localtime(r["mtime"])) if r["mtime"] else "-"
        sz = f"{r['size'] / 1e6:.1f}MB" if r["size"] else "-"
        n = r["records"] if r["records"] is not None else "-"
        out.append(f"  {r['name']:<12} {r['how']:<9} {'ok' if r['exists'] else 'MISSING':<7} {sz:>9} {when:>11} n={n!s:<7} {r['path']}")
    return "\n".join(out)


def fingerprint_warnings(rows):
    """Lines for every data file this run reads that is not the main checkout's (missing, an env override elsewhere, a copy)."""
    out = []
    for r in rows:
        if r["same_as_main"] is False:
            out.append(f"WARNING: {r['name']} is not the main checkout's data ({r['how']}: {r['path']}); "
                       "ranks here may not match main's. Unset the override or set PRINCIPIA_DATA_ROOT.")
        elif not r["exists"] and not r["name"] in ("fts", "internal_db", "lean_cache", "note_index", "lit_cache", "cards", "pace"):
            out.append(f"WARNING: {r['name']} not found at {r['path']}: rows that need it score as misses or fall back to defaults.")
    return out


def report_check(cmp, tolerance=0, fingerprint=()):
    """Print the comparison; return the exit code (1 when any row regressed)."""
    for i, q, old, new in cmp["improved"]:
        print(f"IMPROVED {i} rank {old or 'miss'} -> {new}: {q[:70]!r}")
    for i, q, new in cmp["new"]:
        print(f"NEW      {i} rank {new if new else 'miss'} (not in baseline; run --update-baseline): {q[:70]!r}")
    for i, q, old, new in cmp["regressed"]:
        print(f"REGRESSED {i} rank {old} -> {new or 'miss'}: {q[:70]!r}")
    for w in fingerprint_warnings(fingerprint):
        print(w)
    print(f"baseline check: {len(cmp['regressed'])} regressed, {len(cmp['improved'])} improved, {len(cmp['new'])} new, "
          f"{len(cmp['unmeasured'])} unmeasured (data missing here), {cmp['skipped']} not run now (tolerance {tolerance})")
    return 1 if cmp["regressed"] else 0


def load_baseline(path):
    return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))["rows"]


def write_baseline(path, results, n):
    rows = {r["id"]: baseline_entry(r) for r in results}
    pathlib.Path(path).write_text(json.dumps(dict(n=n, rows=dict(sorted(rows.items()))), ensure_ascii=False, indent=0) + "\n", encoding="utf-8")


def summarize(results, n=10):
    out = {}
    for sc in sorted({r["source_scope"] for r in results}):
        rs = [r for r in results if r["source_scope"] == sc]
        k = len(rs)
        out[sc] = dict(n=k, **{f"hit@{c}": round(sum(1 for r in rs if 0 < r["rank"] <= c) / k, 3) for c in (1, 5, 10) if c <= n},
                       mrr=round(sum(1 / r["rank"] for r in rs if r["rank"]) / k, 3), errors=sum(1 for r in rs if r.get("error")))
    return out


def summarize_groups(results, n=10):
    gs = [dict(r, source_scope=r["group"]) for r in results if r.get("group")]
    return summarize(gs, n) if gs else {}


def table(summary):
    L = [f"{'scope':8} {'n':>3} {'hit@1':>6} {'hit@5':>6} {'hit@10':>7} {'MRR':>6} {'err':>4}"]
    tot = dict(n=0)  # noqa: F841
    for sc, s in summary.items():
        L.append(f"{sc:8} {s['n']:3d} {s.get('hit@1', 0):6.2f} {s.get('hit@5', 0):6.2f} {s.get('hit@10', 0):7.2f} {s['mrr']:6.3f} {s['errors']:4d}")
    return "\n".join(L)


def is_guard(r):
    """A negative row: it expects no particular answer, only that its checks (avoid / all_match / max_count / no_flag) hold."""
    return not r.get("expect")


def pct(xs, p):
    """Nearest-rank percentile (p in 0..100) of a non-empty list."""
    xs = sorted(xs)
    return xs[max(0, min(len(xs) - 1, -(-len(xs) * p // 100) - 1))]


def rank_stats(ranks):
    """Median / p75 / p90 / max of the ranks of the answers that were found (None when none was)."""
    if not ranks:
        return dict(median=None, p75=None, p90=None, max=None)
    xs = sorted(ranks)
    mid = (xs[(len(xs) - 1) // 2] + xs[len(xs) // 2]) / 2
    return dict(median=mid, p75=pct(xs, 75), p90=pct(xs, 90), max=xs[-1])


def answer_stats(rs, n=10):
    """Headline numbers of rows that expect an answer: recall@n = answer in the first n (the default result size),
    coverage = answer at any fetched depth, found/missing at that depth, rank distribution of the found answers, MRR (the
    classic number: a violated check zeroes a row there, but not in recall/coverage, which only ask 'did it show up'),
    plus the count of rows whose extra checks failed. Rows that errored (data missing here) are left out and counted."""
    err = sum(1 for r in rs if r.get("error"))
    rs = [r for r in rs if not r.get("error") and not is_guard(r)]
    k = len(rs)
    deep = [r.get("deep", r["rank"]) for r in rs]
    top = [d for d in deep if 0 < d <= n]
    found = [d for d in deep if d]
    f = lambda x: round(x / k, 3) if k else None  # noqa: E731
    return dict(n=k, errors=err, **{f"recall@{n}": f(len(top))}, coverage=f(len(found)), found=len(found), missing=k - len(found),
                ranks=rank_stats(found), mrr=round(sum(1 / r["rank"] for r in rs if r["rank"]) / k, 3) if k else None,
                violations=sum(1 for r in rs if r.get("violation")))


def guard_stats(rs):
    """Negative rows kept apart from MRR: how many pass their checks and how many hits they return (first n)."""
    rs = [r for r in rs if is_guard(r) and not r.get("error")]
    fails = [dict(id=r["id"], query=r["query"][:90], violation=r.get("violation") or "no hits at all", nhits=r.get("nhits", 0),
                  top3=r.get("top3", [])) for r in rs if not r["rank"]]
    return dict(n=len(rs), passed=len(rs) - len(fails), mean_hits=round(sum(r.get("nhits", 0) for r in rs) / len(rs), 1) if rs else None,
                failing=fails)


def never_returned(results):
    """Rows whose answer is not among the hits at any fetched depth: query, expected ids, and the top 3 hits returned instead."""
    return [dict(id=r["id"], scope=r["source_scope"], group=r.get("group"), query=r["query"][:120], expect=r["expect"],
                 top3=r.get("top3", [])) for r in results if r["expect"] and not r.get("error") and not r.get("deep", r["rank"])]


def load_judged(path):
    """tests/eval/lit_judged.jsonl: {"query", "source_scope", "relevant": [...], "irrelevant": [...], ("args")}; the lists hold
    identity substrings like `expect`. Hits matching neither list are unjudged and ignored by precision."""
    out = []
    p = pathlib.Path(path)
    if p.is_file():
        for l in p.read_text(encoding="utf-8").splitlines():
            l = l.strip()
            if l and not l.startswith("#"):
                q = json.loads(l)
                assert q.get("query") and q.get("source_scope") and (q.get("relevant") or q.get("irrelevant")), f"{path}: bad row {l[:60]}"
                out.append(q)
    return out


def judged_precision(q, hits, n=10):
    """(relevant, irrelevant) counts among the first n hits; a hit on both lists counts as relevant."""
    rel, irr = [x.lower() for x in q.get("relevant") or []], [x.lower() for x in q.get("irrelevant") or []]
    a = b = 0
    for h in hits[:n]:
        t = identity(h)
        if any(x in t for x in rel):
            a += 1
        elif any(x in t for x in irr):
            b += 1
    return a, b


def judged_report(rows, n, runner=None, extra=()):
    """Run each judged query and pool: precision@n over judged hits (relevant / (relevant + irrelevant)) and the judged share of the top n."""
    per, A, B = [], 0, 0
    for q in rows:
        if q["source_scope"] == "prior":
            cmd = [os.path.join(ROOT, "p"), "prior", q["query"], "--no-refresh"]
        else:
            cmd = [os.path.join(ROOT, "p"), "lit", q["source_scope"], q["query"]]
        cmd += ["--json", "--n", str(n)] + list(q.get("args") or []) + list(extra)
        try:
            hits = parse_hits((runner or subprocess.run)(cmd, capture_output=True, text=True, timeout=180, cwd=ROOT).stdout) or []
        except Exception:  # noqa: BLE001
            continue
        a, b = judged_precision(q, hits, n)
        A, B = A + a, B + b
        per.append(dict(query=q["query"][:80], scope=q["source_scope"], relevant=a, irrelevant=b, shown=min(n, len(hits))))
    shown = sum(p["shown"] for p in per)
    return dict(queries=len(per), judged_hits=A + B, precision=round(A / (A + B), 3) if A + B else None,
                judged_share=round((A + B) / shown, 3) if shown else None, rows=per)


def build_report(results, n=10, cover=100, judged=None):
    """The whole 'what is wrong' report as one dict: per scope and per group answer stats, guard rows, the never-returned list."""
    scopes = sorted({r["source_scope"] for r in results})
    groups = sorted({r["group"] for r in results if r.get("group")})
    return dict(n=n, cover_depth=max(cover, n),
                scopes={sc: answer_stats([r for r in results if r["source_scope"] == sc], n) for sc in scopes},
                groups={g: answer_stats([r for r in results if r.get("group") == g], n) for g in groups},
                all=answer_stats(results, n), guards=guard_stats(results), never_returned=never_returned(results),
                **({"judged": judged} if judged else {}))


def report_text(rep):
    n, c = rep["n"], rep["cover_depth"]
    fm = lambda v: "-" if v is None else f"{v:g}"  # noqa: E731
    L = ["", f"ANSWER FOUND (rows with an expected answer; recall@{n} = in the first {n}; coverage = at any depth up to {c}; MRR as above)",
         f"{'':14} {'rows':>4} {'recall@' + str(n):>9} {'coverage':>8} {'found':>5} {'miss':>4} {'rank med':>8} {'p75':>4} {'p90':>4} {'max':>4} {'MRR':>6} {'viol':>4}"]

    def row(name, s):
        rk = s["ranks"]
        return (f"{name:14.14} {s['n']:4d} {s.get(f'recall@{n}') or 0:9.2f} {s['coverage'] or 0:8.2f} {s['found']:5d} {s['missing']:4d} "
                f"{fm(rk['median']):>8} {fm(rk['p75']):>4} {fm(rk['p90']):>4} {fm(rk['max']):>4} {s['mrr'] or 0:6.3f} {s['violations']:4d}")
    L += [row(sc, s) for sc, s in rep["scopes"].items()]
    L.append(row("ALL", rep["all"]))
    if rep["groups"]:
        L.append("groups:")
        L += [row(g, s) for g, s in rep["groups"].items()]
    g = rep["guards"]
    L += ["", f"GUARD ROWS (expect no particular answer; not in the numbers above): {g['passed']}/{g['n']} pass, "
              f"mean {g['mean_hits']} hits returned in the first {n}"]
    L += [f"  FAIL {f['id']} {f['query']!r}: {f['violation']}" for f in g["failing"]]
    nr = rep["never_returned"]
    L += ["", f"NEVER RETURNED (answer not found at any depth up to {c}): {len(nr)}"]
    for r in nr:
        top = " | ".join(f"{h['id'][:24]} {h['title'][:36]}".strip() for h in r["top3"]) or "(no hits)"
        L.append(f"  [{r['scope']}] {r['query'][:70]!r} want {r['expect'][:2]}\n      got: {top}")
    j = rep.get("judged")
    if j:
        L += ["", f"JUDGED PRECISION@{n}: {j['precision']} over {j['judged_hits']} judged hits in {j['queries']} queries "
                  f"({j['judged_share']} of the shown hits are judged; unjudged hits are ignored)"]
    return "\n".join(L)


def all_fixture_default():
    sys.path.insert(0, ROOT)
    from principia.litsrc import replay
    return replay.default_path()


def run_all_eval(a):
    """`lit all` over tests/eval/lit_all_queries.jsonl with every live source answered from the recorded fixture
    (PRINCIPIA_LIT_REPLAY), once per fusion order; prints recall@10 (= hit@10), hit@1, hit@5, MRR and judged P@10 for each.
    --all-record runs the same rows live once (network, paced) and appends the answers to the fixture."""
    sys.path.insert(0, ROOT)
    from principia import flags
    fixture = a.fixture or all_fixture_default()
    qs = load_queries(a.all_queries)
    if a.public:
        qs = [q for q in qs if not q.get("private")]
    for q in qs:
        q["args"] = list(q.get("args") or []) + ["--no-enrich"]  # enrichment calls the network after the merge; it never changes the order
    if a.all_record:
        flags.override("PRINCIPIA_LIT_RECORD", fixture)
        flags.override("PRINCIPIA_LIT_REPLAY", None)
        orders = ["rrf"]
    else:
        if not os.path.exists(fixture):
            print(f"no fixture at {fixture}: run --all-record first (local-only file, never committed)", file=sys.stderr)
            return 2
        flags.override("PRINCIPIA_LIT_REPLAY", fixture)
        flags.override("PRINCIPIA_LIT_RECORD", None)
        orders = ["rrf", "fit"] if a.fusion == "both" else [a.fusion]
    judged = [j for j in (load_judged(a.judged) if a.judged else []) if j["source_scope"] == "all"]
    report = {}
    for order in orders:
        flags.override("PRINCIPIA_LIT_FUSION", order)
        with ThreadPoolExecutor(a.jobs) as ex:
            res = list(ex.map(lambda q: run_query(q, a.n), qs))
        jr = judged_report(judged, a.n, extra=["--no-enrich"]) if judged else None
        report[order] = dict(summary=summarize(res, a.n)["all"], groups=summarize_groups(res, a.n),
                             judged=jr and {k: jr[k] for k in ("queries", "judged_hits", "precision", "judged_share")},
                             misses=[r["query"] for r in res if not r["rank"]], errors=sum(1 for r in res if r.get("error")))
    if a.all_record:
        print(f"recorded {len(qs)} queries into {fixture}")
        return 0
    print(fusion_table(report, a.n))
    out = a.out or os.path.join(ROOT, "log", "lit_eval", "all-offline-" + datetime.date.today().isoformat() + ".json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as fh:
        json.dump(report, fh, ensure_ascii=False, indent=1)
    print("wrote", os.path.relpath(out, ROOT))
    return 0


def fusion_table(report, n=10):
    L = [f"{'fusion':7} {'n':>3} {'recall@10':>9} {'hit@1':>6} {'hit@5':>6} {'MRR':>6} {'judged P@10':>12} {'err':>4}"]
    for order, r in report.items():
        s, j = r["summary"], r.get("judged") or {}
        p = j.get("precision")
        L.append(f"{order:7} {s['n']:3d} {s.get('hit@10', 0):9.2f} {s.get('hit@1', 0):6.2f} {s.get('hit@5', 0):6.2f} {s['mrr']:6.3f} "
                 f"{(f'{p:.3f}' if p is not None else '-'):>12} {r['errors']:4d}")
    return "\n".join(L)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--queries", default=os.path.join(ROOT, "tests", "eval", "lit_queries.jsonl"))
    ap.add_argument("--scope", help="comma list; default every offline scope in the file")
    ap.add_argument("--n", type=int, default=10)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--live", action="store_true", help="also run non-offline scopes (network, rate-limited)")
    ap.add_argument("--out")
    ap.add_argument("--show-misses", action="store_true")
    ap.add_argument("--public", action="store_true", help="skip queries marked private (notes, work memos: absent on a public clone)")
    ap.add_argument("--half", choices=("A", "B"), help="deterministic split by sha1(query): A = tuning half, B = held out")
    ap.add_argument("--check", action="store_true", help="compare per-row ranks with --baseline; exit 1 if any row regressed (pass -> miss, or rank worse)")
    ap.add_argument("--update-baseline", action="store_true", help="write this run's per-row ranks to --baseline (run on the full offline set)")
    ap.add_argument("--baseline", default=os.path.join(ROOT, "tests", "eval", "lit_baseline.json"))
    ap.add_argument("--tolerance", type=int, default=0, help="--check: a rank may worsen by this many places before it counts (default 0)")
    ap.add_argument("--cover-depth", type=int, default=100, help="fetch this many hits per query for the coverage numbers and the never-returned list (ranks/checks still use --n)")
    ap.add_argument("--json", action="store_true", help="print the report as JSON on stdout (instead of the tables); the same data is in the --out file under `report`")
    ap.add_argument("--report", action="store_true", help="print the text report even with --check (default: shown unless --check)")
    ap.add_argument("--judged", default=os.path.join(ROOT, "tests", "eval", "lit_judged.jsonl"), help="judged pool for precision@n ('' to skip)")
    ap.add_argument("--quick", action="store_true", help="skip the slow `prior` scope and `web` (the pre-commit hook's subset)")
    ap.add_argument("--all-offline", action="store_true", help="run the `lit all` rows (--all-queries) from recorded live answers, per fusion order (#378)")
    ap.add_argument("--all-record", action="store_true", help="run those rows live once and record the live answers to --fixture (network; local file)")
    ap.add_argument("--fusion", choices=("rrf", "fit", "both"), default="both", help="--all-offline: which PRINCIPIA_LIT_FUSION order(s)")
    ap.add_argument("--fixture", help="recorded live answers (default log/lit_cache/all_fixture.jsonl, local-only)")
    ap.add_argument("--all-queries", default=os.path.join(ROOT, "tests", "eval", "lit_all_queries.jsonl"))
    a = ap.parse_args(argv)
    if a.all_offline or a.all_record:
        return run_all_eval(a)
    if a.quick and not a.scope:
        a.scope = ",".join(sorted(OFFLINE - {"prior", "web"}))
    pin_to_main()
    fp = data_fingerprint()
    if fp:
        print(fingerprint_text(fp), file=sys.stderr if a.json else sys.stdout)
    qs = load_queries(a.queries)
    want = set(a.scope.split(",")) if a.scope else None
    qs = [q for q in qs if (want is None or q["source_scope"] in want) and (a.live or q["source_scope"] in OFFLINE)]
    if a.public:
        qs = [q for q in qs if not q.get("private")]
    if a.half:
        qs = [q for q in qs if half_of(q["query"]) == a.half]
    if not qs:
        print("no queries selected", file=sys.stderr)
        return 2
    with ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(lambda q: run_query(q, a.n, cover=a.cover_depth), qs))
    summ = summarize(res, a.n)
    gsum = summarize_groups(res, a.n)
    jrows = [j for j in (load_judged(a.judged) if a.judged else []) if j["source_scope"] in {q["source_scope"] for q in qs}]
    rep = build_report(res, a.n, a.cover_depth, judged_report(jrows, a.n) if jrows else None)
    rep["data"] = fp
    if a.json:
        print(json.dumps(rep, ensure_ascii=False, indent=1))
    else:
        print(table(summ))
        if gsum:
            print(table(gsum))
        if a.report or not a.check:
            print(report_text(rep))
    if a.show_misses:
        for r in res:
            if not r["rank"]:
                print(f"MISS [{r['source_scope']}] {r['query']!r} want {r['expect']} {r.get('error') or r.get('violation') or r.get('top')}")
    out = a.out or os.path.join(ROOT, "log", "lit_eval", datetime.date.today().isoformat() + ".json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as fh:
        json.dump(dict(date=datetime.date.today().isoformat(), n=a.n, summary=summ, groups=gsum, report=rep, results=res), fh, ensure_ascii=False, indent=1)
    print("wrote", os.path.relpath(out, ROOT), file=sys.stderr if a.json else sys.stdout)
    if a.update_baseline:
        if a.scope or a.public or a.half:
            print("refusing to write a baseline from a subset run (--scope/--public/--half/--quick)", file=sys.stderr)
            return 2
        write_baseline(a.baseline, res, a.n)
        print("wrote baseline", os.path.relpath(a.baseline, ROOT), f"({len(res)} rows)")
    if a.check:
        return report_check(compare(res, load_baseline(a.baseline), a.tolerance), a.tolerance, fp)
    return 0


if __name__ == "__main__":
    sys.exit(main())
