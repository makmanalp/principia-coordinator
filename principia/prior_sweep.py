"""Prior-art sweep: rank every new project note against the local corpus (no LLM, no cost).

  principia prior --sweep [--since ISO | --since-last] [--min-score S] [--authors all|others|mali]
                          [--out FILE] [--limit N]

--since-last (default when no --since) reads/updates log/prior_sweep.json: {"last": ISO, "swept": [note ids]}.
Notes come from the small server-side search (GET /api/collatz/notes?since=) and one GET /api/collatz/note per
new note; nothing pages whole channels. Output: a candidates TSV (score >= --min-score) and a short summary.
Procedure for the sweep worker: docs/PRIOR-SWEEP.md. A miss is not novelty; a hit only means "read the paper".
"""
import datetime as dt
import json
import sys
import time

from principia import paths

STATE = paths.LOG / "prior_sweep.json"
DEFAULT_MIN = 30.0
FIRST_RUN_HOURS = 6
COLS = ["note", "author", "title", "score", "best_paper", "link", "why", "second_paper", "second_score"]


def iso(ms):
    return dt.datetime.fromtimestamp(ms / 1000, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def load_state(path=None):
    try:
        with open(path or STATE) as f:
            s = json.load(f)
    except (OSError, ValueError):
        s = {}
    s.setdefault("last", None)
    s.setdefault("swept", [])
    return s


def save_state(s, path=None):
    paths.write_json(path or STATE, s)


def list_notes(since, search=None, page=100, maxpages=20):
    """New notes since an ISO time: [{id,title,author,created_at}] oldest first."""
    if search is None:
        from principia import api
        search = api.notes_search
    out, off = [], None
    for _ in range(maxpages):
        d = search(None, since=since, limit=page, offset=off) or {}
        out += d.get("notes") or []
        off = d.get("next_offset")
        if not off:
            break
    return sorted(out, key=lambda n: n.get("created_at") or 0)


def fetch_body(nid):
    from principia import api
    return (api.note(nid) or {}).get("body") or ""


def rank_note(text, prior_fn=None):
    """-> (score, best_paper, link, why, second_paper, second_score)."""
    from principia import corpus
    rows, _consts, _claims = (prior_fn or corpus.prior)(text, 2)
    if not rows:
        return 0.0, "", "", "", "", 0.0
    r, sc, why = rows[0]
    s2 = rows[1] if len(rows) > 1 else None
    return (sc, r.get("citation", ""), corpus.link(r), why[0] if why else "",
            s2[0].get("citation", "") if s2 else "", s2[1] if s2 else 0.0)


def wanted(author, authors):
    return authors == "all" or (authors == "mali") == (author == "mali")


def sweep(since=None, since_last=True, min_score=DEFAULT_MIN, authors="all", state_path=None, search=None,
          body_fn=None, prior_fn=None, now=None):
    """Return (rows_over_threshold, n_swept, n_total_scores_list, new_state). Does not write files."""
    st = load_state(state_path)
    if since_last and not since:
        since = st["last"] or iso((now or time.time()) * 1000 - FIRST_RUN_HOURS * 3600e3)
    seen = set(st["swept"]) if since_last else set()
    notes = [n for n in list_notes(since, search) if n.get("id") not in seen and wanted(n.get("author"), authors)]
    rows, scores = [], []
    for n in notes:
        text = (body_fn or fetch_body)(n["id"])
        sc, best, lnk, why, second, sc2 = rank_note(text, prior_fn)
        scores.append(sc)
        if sc >= min_score:
            rows.append(dict(note=n["id"], author=n.get("author") or "", title=(n.get("title") or "")[:120],
                             score=round(sc, 1), best_paper=best[:140], link=lnk, why=why[:240],
                             second_paper=second[:140], second_score=round(sc2, 1)))
    rows.sort(key=lambda r: -r["score"])
    last = max([n.get("created_at") or 0 for n in notes] + [0])
    new = {"last": iso(last) if last else st["last"], "swept": sorted(seen | {n["id"] for n in notes})[-5000:]}
    if not last and not st["last"]:
        new["last"] = since
    return rows, len(notes), scores, new


def tsv(rows):
    clean = lambda v: str(v).replace("\t", " ").replace("\n", " ")  # noqa: E731
    return "\n".join(["\t".join(COLS)] + ["\t".join(clean(r[c]) for c in COLS) for r in rows]) + "\n"


def main(argv):
    o = dict(since=None, since_last=False, min_score=DEFAULT_MIN, authors="all", out=None)
    it = iter(argv)
    for a in it:
        if a == "--since":
            o["since"] = next(it, None)
        elif a == "--since-last":
            o["since_last"] = True
        elif a == "--min-score":
            o["min_score"] = float(next(it, DEFAULT_MIN))
        elif a == "--authors":
            o["authors"] = next(it, "all")
        elif a == "--out":
            o["out"] = next(it, None)
        elif a in ("-h", "--help"):
            print(__doc__)
            return 0
        elif a != "--sweep":
            print(f"prior --sweep: unknown argument {a}", file=sys.stderr)
            return 2
    if o["authors"] not in ("all", "others", "mali"):
        print("--authors must be all, others or mali", file=sys.stderr)
        return 2
    if not o["since"]:
        o["since_last"] = True
    try:
        rows, n, scores, new = sweep(o["since"], o["since_last"], o["min_score"], o["authors"])
    except Exception as e:  # noqa: BLE001
        print(f"prior --sweep: {type(e).__name__}: {e}", file=sys.stderr)
        return 1
    out = o["out"] or str(paths.LOG / "prior_sweep_candidates.tsv")
    with open(out, "w") as f:
        f.write(tsv(rows))
    if o["since_last"]:
        save_state(new)
    print(f"prior sweep: {n} note(s) swept, {len(rows)} over min-score {o['min_score']:g}; candidates: {out}")
    for r in rows[:10]:
        print(f"[{r['score']:5.1f}] {r['note']} @{r['author']} {r['title'][:50]} -> {r['best_paper'][:60]} "
              f"| {r['link']} (2nd: {r['second_paper'][:30]} {r['second_score']})")
    return 0
