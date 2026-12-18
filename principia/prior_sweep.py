"""Prior-art sweep: rank every new project note against the local corpus (no LLM, no cost).

  principia prior --sweep [--since ISO | --since-last] [--min-score S] [--authors all|others|mali]
                          [--out FILE] [--resume] [--order IDS_FILE [--only-listed]] [--jargon on|off]
                          [--keep-offtopic] [--with-project] [--show-filtered] [--workers 1|2]

--jargon off: skip the second (jargon-translated) pass; default on: each note is ranked raw and with project terms swapped for
outside terms (principia/jargon.py, from docs/ROSETTA.md), the better score kept, column `pass` = raw|jargon.
Off-topic filter (default on): papers whose title/abstract has no Collatz-type term once Collatz-Wielandt is blanked
(principia/ontopic.py, shared with work/corpus/new_digest.py) are skipped as matches; --keep-offtopic turns it off,
--show-filtered prints the papers that were dropped (and how many notes each topped) after the summary.
--order IDS_FILE: sweep the listed note ids first, in that order (one id per line, first column); --only-listed skips the rest.
--since-last (default when no --since; --resume is the same and also keeps the done ids with --since) reads/updates log/prior_sweep.json: {"last": ISO, "swept": [note ids]}.
Notes come from the small server-side search (GET /api/collatz/notes?since=) and one GET /api/collatz/note per
new note; nothing pages whole channels. Output: a candidates TSV (score >= --min-score) and a short summary ending in a
"repeat winners" line (the papers that topped the most notes this run, with counts; a hub paper is a symptom).
Index: the unified local index when built (principia/unified.py: claims also match aac, Stacks, fc, oam, sc, md, ccc, pa and
reservoir records; constants match corpus papers), else the corpus index; PRINCIPIA_LIT_ENGINE=old forces the corpus one.
Procedure for the sweep worker: docs/PRIOR-SWEEP.md. A miss is not novelty; a hit only means "read the paper".
"""
import collections
import datetime as dt
import json
import functools
import os
import sys
import time

from principia import paths

STATE = paths.LOG / "prior_sweep.json"
DEFAULT_MIN = 30.0
FIRST_RUN_HOURS = 6
REPEAT_K = 4  # a paper may top this many notes of one sweep at full score; each win after that is scaled by K/wins (backlog #272)
COLS = ["note", "author", "title", "score", "best_paper", "link", "why", "second_paper", "second_score", "pass"]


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
            if hasattr(e, "close"):
                e.close()  # a retried HTTPError holds its response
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
    """Note text: the local page cache first (`./p notes scan` fills it), else one API request."""
    try:
        from principia import notefetch
        idx = _note_index()
        slug = idx["notes"].get(nid)
        body = notefetch.cached_body(slug) if slug else None
        sec = notefetch.section(body, nid) if body else None
        if sec:
            return sec
    except Exception:  # noqa: BLE001
        pass
    from principia import api
    return (api.note(nid) or {}).get("body") or ""


@functools.lru_cache(maxsize=1)
def _note_index():
    from principia import notefetch
    return notefetch.load_index()


def rank_note(text, prior_fn=None, jargon=True, ontopic=False, dropped=None, lit_only=True):
    """-> (score, best_paper, link, why, second_paper, second_score, pass).

    Two passes: the raw text, and the text with project terms swapped for outside terms (principia/jargon.py,
    from docs/ROSETTA.md); the better top score wins per note. pass is "raw" or "jargon"; when jargon wins, `why`
    ends with the substitutions used. No substitution found: one pass only."""
    from principia import corpus, unified
    base = prior_fn or ((lambda t, n: corpus.unified_prior(t, n, lit_only=lit_only)) if unified.engine() == "unified" else corpus.prior)
    if ontopic:  # ask for more rows, drop off-topic papers (Collatz-Wielandt, tensor spectra), keep the top 2 of the rest
        from principia import ontopic as ot

        def fn(t, n):
            rows, c, cl = base(t, 8)
            keep = [x for x in rows if not ot.off_sense_record(x[0]) and not ot.non_collatz_source(x[0])]
            if dropped is not None:
                dropped.extend((x[0].get("citation", ""), corpus.link(x[0]), x[1]) for x in rows if x not in keep)
            return keep[:n], c, cl
    else:
        fn = base
    rows, _consts, _claims = fn(text, 2)
    won, subs = "raw", []
    if jargon:
        from principia import jargon as jg
        t2, subs = jg.translate(text)
        if subs:
            rows2, _c, _cl = fn(t2, 2)
            if rows2 and (not rows or rows2[0][1] > rows[0][1]):
                rows, won = rows2, "jargon"
    if not rows:
        return 0.0, "", "", "", "", 0.0, "raw"
    r, sc, why = rows[0]
    s2 = rows[1] if len(rows) > 1 else None
    w = why[0] if why else ""
    if won == "jargon":
        w = f"{w[:140]} [jargon: {'; '.join(subs)[:90]}]"
    from principia import ontopic as ot
    if ot.audit_of(text, r.get("citation", "")):  # a pin/audit note of the very paper it matches: mark, so a judge skips it
        w = f"[audit of this paper: the note pins it] {w}"
    return (sc, r.get("citation", ""), corpus.link(r), w,
            s2[0].get("citation", "") if s2 else "", s2[1] if s2 else 0.0, won)


def wanted(author, authors):
    return authors == "all" or (authors == "mali") == (author == "mali")


def append_rows(path, rows):
    new = not os.path.exists(path) or os.path.getsize(path) == 0
    with open(path, "a") as f:
        if new:
            f.write("\t".join(COLS) + "\n")
        if rows:
            f.write(tsv(rows).split("\n", 1)[1])


_JOB = None


def _run_job(n):
    return _JOB(n)


def _rank_one(n, body_fn, retry, prior_fn, jargon, ontopic, lit_only=True):
    """Fetch and rank one note (runs in a worker process when --workers > 1). -> result tuple, or the exception."""
    try:
        text = with_retry(body_fn or fetch_body, n["id"], **retry)
        drop = []
        return rank_note(text, prior_fn, jargon, ontopic, drop, lit_only) + (drop,)
    except Exception as e:  # noqa: BLE001
        return e


def sweep(since=None, since_last=True, min_score=DEFAULT_MIN, authors="all", state_path=None, search=None,
          body_fn=None, prior_fn=None, now=None, tsv_path=None, progress=25, waits=None, sleep=None, clock=None, order=None, only_listed=False, jargon=True, ontopic=False, dropped=None, workers=1, wins_out=None, lit_only=True):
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
    if order:  # priority list of note ids: listed notes first, in list order; the rest after (oldest first) unless only_listed
        rank = {nid: i for i, nid in enumerate(order)}
        notes = [n for n in notes if not only_listed or n.get('id') in rank]
        notes.sort(key=lambda n: (rank.get(n.get('id'), len(rank)), n.get('created_at') or 0))
    rows, scores, skipped, done = [], [], [], set(seen)
    wins = collections.Counter(st.get("wins") or {}) if since_last else collections.Counter()  # best paper -> notes it topped over min_score; kept in the state file until the sweep finishes, so a resumed run keeps damping
    t0, clock = (clock or time.time)(), clock or time.time
    global _JOB
    _JOB = lambda n: _rank_one(n, body_fn, retry, prior_fn, jargon, ontopic, lit_only)  # noqa: E731
    pool = None
    if workers > 1 and len(notes) > workers and prior_fn is None:  # fork: each worker opens its own index connection
        import multiprocessing
        pool = multiprocessing.get_context("fork").Pool(workers)
        results = pool.imap(_run_job, notes, chunksize=1)
    else:
        results = map(_run_job, notes)
    for k, (n, res) in enumerate(zip(notes, results), 1):
        try:
            if isinstance(res, Exception):
                raise res
            sc, best, lnk, why, second, sc2, won, drop = res
            if dropped is not None:
                dropped.extend(drop)
        except Exception as e:  # noqa: BLE001
            skipped.append({"note": n["id"], "created_at": n.get("created_at") or 0, "reason": f"{type(e).__name__}: {e}"[:200]})
            print(f"  skipped {n['id']}: {skipped[-1]['reason']}", file=sys.stderr)
        else:
            if sc >= min_score and best:  # one paper winning for many unrelated notes is a symptom, not evidence
                wins[best] += 1
                if wins[best] > REPEAT_K:
                    sc *= REPEAT_K / wins[best]
                    why = f"{why[:240]} [repeat winner x{wins[best]}, score damped]"
            scores.append(sc)
            done.add(n["id"])
            if sc >= min_score:
                row = dict(note=n["id"], author=n.get("author") or "", title=(n.get("title") or "")[:120],
                           score=round(sc, 1), best_paper=best[:140], link=lnk, why=why[:300],
                           second_paper=second[:140], second_score=round(sc2, 1), **{"pass": won})
                rows.append(row)
                if tsv_path:
                    append_rows(tsv_path, [row])
        if tsv_path and since_last:
            save_state(dict(st, swept=sorted(done)[-50000:], skipped=skipped, wins=dict(wins)), state_path)
        if progress and (k % progress == 0 or k == len(notes)):
            el = clock() - t0
            eta = el / k * (len(notes) - k)
            print(f"  sweep {k}/{len(notes)} notes, {el:.0f}s elapsed, ETA {eta:.0f}s", file=sys.stderr)
    if pool:
        pool.close()
        pool.join()
    if wins_out is not None:
        wins_out.update(wins)
    rows.sort(key=lambda r: -r["score"])
    last = max([n.get("created_at") or 0 for n in notes] + [0])
    if skipped:  # keep the high-water mark below the first failure so the next run fetches it again
        last = min(last, min(x["created_at"] for x in skipped) - 1)
    new = {"last": iso(last) if last > 0 else st["last"], "swept": sorted(done)[-50000:], "skipped": skipped, "wins": {}}
    if not last and not st["last"]:
        new["last"] = since
    return rows, len(notes) - len(skipped), scores, new


def repeat_footer(wins, top=5):
    """One line: the papers that topped the most notes this run ('repeat winners', a hubness symptom), with counts."""
    best = [(p, c) for p, c in sorted(wins.items(), key=lambda kv: (-kv[1], kv[0])) if c >= 2][:top]
    if not best:
        return "repeat winners: none (no paper topped two notes)"
    return "repeat winners: " + "; ".join(f"{p[:60]} x{c}" for p, c in best) + f" (damped past {REPEAT_K} notes)"


def tsv(rows):
    clean = lambda v: str(v).replace("\t", " ").replace("\n", " ")  # noqa: E731
    return "\n".join(["\t".join(COLS)] + ["\t".join(clean(r[c]) for c in COLS) for r in rows]) + "\n"


def main(argv):
    o = dict(workers=1, since=None, since_last=False, min_score=DEFAULT_MIN, authors="all", out=None, order=None, only=False, jargon=True, ontopic=True, show=False, lit_only=True)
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
        elif a == "--order":
            o["order"] = [l.split()[0] for l in open(next(it)) if l.strip() and not l.startswith("#")]
        elif a == "--workers":
            o["workers"] = max(1, min(2, int(next(it, 1))))
        elif a == "--jargon":
            o["jargon"] = next(it, "on") != "off"
        elif a == "--with-project":
            o["lit_only"] = False
        elif a == "--keep-offtopic":
            o["ontopic"] = False
        elif a == "--show-filtered":
            o["show"] = True
        elif a == "--only-listed":
            o["only"] = True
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
    dropped, wins = [], {}
    try:
        rows, n, scores, new = sweep(o["since"], o["since_last"], o["min_score"], o["authors"], tsv_path=out, order=o["order"], only_listed=o["only"], jargon=o["jargon"], ontopic=o["ontopic"], dropped=dropped, workers=o["workers"], wins_out=wins, lit_only=o["lit_only"])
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
    print(repeat_footer(wins))
    if o["show"] or dropped:
        import collections
        cnt = collections.Counter((c, l) for c, l, _ in dropped)
        print(f"off-topic filter: {len(cnt)} paper(s) dropped from matches ({len(dropped)} note-hits)" + ("" if o["show"] else "; --show-filtered lists them"))
        for (c, l), k in (cnt.most_common() if o["show"] else []):
            print(f"  x{k} {c[:90]} | {l}")
    return 0
