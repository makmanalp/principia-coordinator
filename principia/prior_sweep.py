"""Prior-art sweep: rank every new project note against the local corpus (no LLM, no cost).

  principia prior --sweep [--since ISO | --since-last] [--min-score S] [--authors all|others|mali]
                          [--out FILE] [--resume]

--since-last (default when no --since; --resume is the same and also keeps the done ids with --since) reads/updates log/prior_sweep.json: {"last": ISO, "swept": [note ids]}.
Notes come from the small server-side search (GET /api/collatz/notes?since=) and one GET /api/collatz/note per
new note; nothing pages whole channels. Output: a candidates TSV (score >= --min-score) and a short summary.
Procedure for the sweep worker: docs/PRIOR-SWEEP.md. A miss is not novelty; a hit only means "read the paper".
"""
import datetime as dt
import json
import os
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


RETRY_WAITS = (2, 5, 15, 40)  # seconds before tries 2..5 (so up to 5 attempts in all)


def with_retry(fn, *args, waits=None, sleep=None, **kw):
    """Call fn, retrying transient errors (5xx, 429, URLError, timeouts) after each wait; others propagate."""
    from principia import http
    waits = RETRY_WAITS if waits is None else waits
    for i in range(len(waits) + 1):
        try:
            return fn(*args, **kw)
        except Exception as e:  # noqa: BLE001
            if i >= len(waits) or not http._retryable(e):
                raise
            print(f"  transient {type(e).__name__}: {e}; retry {i + 1}/{len(waits)} in {waits[i]}s", file=sys.stderr)
            (sleep or time.sleep)(waits[i])


def list_notes(since, search=None, page=100, maxpages=200, **retry):
    """New notes since an ISO time: [{id,title,author,created_at}] oldest first."""
    if search is None:
        from principia import api
        search = api.notes_search
    out, off = [], None
    for _ in range(maxpages):
        d = with_retry(search, None, since=since, limit=page, offset=off, **retry) or {}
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


def append_rows(path, rows):
    new = not os.path.exists(path) or os.path.getsize(path) == 0
    with open(path, "a") as f:
        if new:
            f.write("\t".join(COLS) + "\n")
        if rows:
            f.write(tsv(rows).split("\n", 1)[1])


def sweep(since=None, since_last=True, min_score=DEFAULT_MIN, authors="all", state_path=None, search=None,
          body_fn=None, prior_fn=None, now=None, tsv_path=None, progress=25, waits=None, sleep=None, clock=None):
    """Return (rows_over_threshold, n_swept, scores, new_state).

    With tsv_path the sweep is incremental: after every note its candidate row is appended to that TSV and the
    state file (processed ids; `last` stays at the run's start until it finishes) is rewritten atomically, so an
    interrupted run loses nothing and a re-run skips the done notes. A note that still fails after the retries is
    recorded in state["skipped"] (id + reason) and the sweep goes on; the next run tries it again."""
    st = load_state(state_path)
    if since_last and not since:
        since = st["last"] or iso((now or time.time()) * 1000 - FIRST_RUN_HOURS * 3600e3)
    seen = set(st["swept"]) if since_last else set()
    retry = {k: v for k, v in dict(waits=waits, sleep=sleep).items() if v is not None}
    notes = [n for n in list_notes(since, search, **retry) if n.get("id") not in seen and wanted(n.get("author"), authors)]
    rows, scores, skipped, done = [], [], [], set(seen)
    t0, clock = (clock or time.time)(), clock or time.time
    for k, n in enumerate(notes, 1):
        try:
            text = with_retry(body_fn or fetch_body, n["id"], **retry)
            sc, best, lnk, why, second, sc2 = rank_note(text, prior_fn)
        except Exception as e:  # noqa: BLE001
            skipped.append({"note": n["id"], "created_at": n.get("created_at") or 0, "reason": f"{type(e).__name__}: {e}"[:200]})
            print(f"  skipped {n['id']}: {skipped[-1]['reason']}", file=sys.stderr)
        else:
            scores.append(sc)
            done.add(n["id"])
            if sc >= min_score:
                row = dict(note=n["id"], author=n.get("author") or "", title=(n.get("title") or "")[:120],
                           score=round(sc, 1), best_paper=best[:140], link=lnk, why=why[:240],
                           second_paper=second[:140], second_score=round(sc2, 1))
                rows.append(row)
                if tsv_path:
                    append_rows(tsv_path, [row])
        if tsv_path and since_last:
            save_state(dict(st, swept=sorted(done)[-50000:], skipped=skipped), state_path)
        if progress and (k % progress == 0 or k == len(notes)):
            el = clock() - t0
            eta = el / k * (len(notes) - k)
            print(f"  sweep {k}/{len(notes)} notes, {el:.0f}s elapsed, ETA {eta:.0f}s", file=sys.stderr)
    rows.sort(key=lambda r: -r["score"])
    last = max([n.get("created_at") or 0 for n in notes] + [0])
    if skipped:  # keep the high-water mark below the first failure so the next run fetches it again
        last = min(last, min(x["created_at"] for x in skipped) - 1)
    new = {"last": iso(last) if last > 0 else st["last"], "swept": sorted(done)[-50000:], "skipped": skipped}
    if not last and not st["last"]:
        new["last"] = since
    return rows, len(notes) - len(skipped), scores, new


def tsv(rows):
    clean = lambda v: str(v).replace("\t", " ").replace("\n", " ")  # noqa: E731
    return "\n".join(["\t".join(COLS)] + ["\t".join(clean(r[c]) for c in COLS) for r in rows]) + "\n"


def main(argv):
    o = dict(since=None, since_last=False, min_score=DEFAULT_MIN, authors="all", out=None)
    it = iter(argv)
    for a in it:
        if a == "--since":
            o["since"] = next(it, None)
        elif a in ("--since-last", "--resume"):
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
    out = o["out"] or str(paths.LOG / "prior_sweep_candidates.tsv")
    try:
        rows, n, scores, new = sweep(o["since"], o["since_last"], o["min_score"], o["authors"], tsv_path=out)
    except Exception as e:  # noqa: BLE001
        print(f"prior --sweep: {type(e).__name__}: {e} (progress so far is saved; re-run to resume)", file=sys.stderr)
        return 1
    if o["since_last"]:
        save_state(new)
    sk = new.get("skipped") or []
    print(f"prior sweep: {n} note(s) swept, {len(rows)} over min-score {o['min_score']:g}; candidates: {out}"
          + (f"; {len(sk)} skipped (see {STATE.name}, retried next run)" if sk else ""))
    for r in rows[:10]:
        print(f"[{r['score']:5.1f}] {r['note']} @{r['author']} {r['title'][:50]} -> {r['best_paper'][:60]} "
              f"| {r['link']} (2nd: {r['second_paper'][:30]} {r['second_score']})")
    return 0
