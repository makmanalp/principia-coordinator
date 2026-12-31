"""Prior-art sweep: rank every new project note against the local corpus (no LLM, no cost).

  principia prior --sweep [--since ISO | --since-last] [--min-score S] [--authors all|others|mali]
                          [--out FILE] [--resume] [--order IDS_FILE [--only-listed]] [--jargon on|off]
                          [--keep-offtopic] [--with-project] [--show-filtered] [--workers 1-4]
                          [--no-fetch] [--fetch-limit N]
  principia prior --fetch-fulltext [--out FILE] [--dry-run] [--fetch-limit N]   (text columns + fetch list for an existing TSV)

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
import re
import sys
import time

from principia import flags, paths
from principia.procpool import pool_context

STATE = paths.LOG / "prior_sweep.json"
DEFAULT_MIN = 30.0
FIRST_RUN_HOURS = 6
REPEAT_K = 5  # a paper may top this many notes of one sweep at full score; each win after that is folded (one "+N more notes" line per paper) and, unless the note is a pin/audit, scaled by K/wins (#272, #338)
MIN_SIG = 5  # a decimal with 4 or fewer significant digits is not constant evidence in the sweep (#338)
PIN_BOOST = 1.3  # a literature pin / audit / validation note: it reports on a paper, so a hit is benign and usually the paper it names (77% of the judged pin hits at >= 30 are positive, 20% of the others)
STMT_BOOST = 1.05  # the evidence is a statement match, not abstract vocabulary (a tie-breaker: on the judged rows statement evidence is 35% positive, other evidence 31%)
_PIN_HEAD = re.compile(r"\[\s*(?:literature|lit\b|auditor|audit)|\b(?:validation|audit)\b", re.I)
COLS = ["note", "author", "title", "score", "best_paper", "link", "why", "second_paper", "second_score", "pass",
        "second_link", "text1", "text2",  # text1/text2: where each paper's full text is (principia/prior_fulltext.py)
        "run"]  # which sweep wrote the row (UTC start): the candidates file is cumulative (#620)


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


SWEPT_CAP = 50000
SAVE_EVERY = 25  # notes between state-file rewrites (and once at the end)


def trim_swept(done, created, cap=SWEPT_CAP):
    """Sorted ids to keep in the state: all of them, or the `cap` newest by created_at (ids are hashes, so sorting
    them says nothing about age; ids with no known date count as oldest)."""
    if len(done) <= cap:
        return sorted(done)
    return sorted(sorted(done, key=lambda i: (created.get(i, 0), i))[-cap:])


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


NOTE_HEAD = re.compile(r'^## (.*)\n+<a id="(n-[0-9a-f]{10})"></a>\*(\d{4}-\d\d-\d\d \d\d:\d\d) UTC · @([\w.-]+)', re.M)


def list_notes_cached(since, cache=None):
    """list_notes from the local page cache (`./p notes scan` fills it): no network, no page cap.
    -> rows oldest first, or None when there is no cache. Stamps have minute resolution, so a note in the minute
    of `since` is listed again; the swept ids filter it out."""
    import calendar
    import glob

    from principia import notefetch
    files = glob.glob(os.path.join(cache or notefetch.CACHE, "*.md"))
    if not files:
        return None
    floor = 0
    if since:
        t = time.strptime(str(since)[:16].replace("T", " "), "%Y-%m-%d %H:%M")
        floor = int(calendar.timegm(t) * 1000)
    out = {}
    for f in files:
        try:
            with open(f, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError:
            continue
        for m in NOTE_HEAD.finditer(text):
            ms = int(calendar.timegm(time.strptime(m.group(3), "%Y-%m-%d %H:%M")) * 1000)
            if ms >= floor:
                out[m.group(2)] = {"id": m.group(2), "title": m.group(1).strip(), "author": m.group(4), "created_at": ms}
    return sorted(out.values(), key=lambda n: (n["created_at"], n["id"]))


def list_notes(since, search=None, page=100, maxpages=200, **retry):
    """New notes since an ISO time: [{id,title,author,created_at}] oldest first. With no `search` given, the
    local page cache answers (list_notes_cached; PRINCIPIA_SWEEP_API=1 forces the API); the API pages 100 at a
    time and stops at page*maxpages notes."""
    if search is None and not flags.get("PRINCIPIA_SWEEP_API"):
        try:
            rows = list_notes_cached(since)
        except (OSError, ValueError):
            rows = None
        if rows is not None:
            return rows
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


def head_of(text):
    """The note's title line ('## [literature] ...' or the first line)."""
    return ((text or "").lstrip()[:400].split("\n", 1)[0]).lstrip("# ").strip()


def is_pin(text):
    """A literature pin / audit / validation note, from its title (or leading channel tag)."""
    return bool(_PIN_HEAD.search(head_of(text)))


def boosts(text, whys):
    """(factor, tags) for a top row: PIN_BOOST for a pin/audit/validation note, STMT_BOOST when a claim matched a paper's
    statement (not only its abstract or text)."""
    f, tags = 1.0, []
    if is_pin(text):
        f *= PIN_BOOST
        tags.append("pin")
    if any("~ statement:" in w for w in whys or []):
        f *= STMT_BOOST
        tags.append("statement")
    return f, tags


def apply_repeat(wins, best, sc, why, pin=False, k=None, fold=True):
    """Count one more over-threshold win for `best` (wins is a Counter). Past the k-th win the hit is folded (marked in `why`,
    shown once per paper as '+N more notes') and its score scaled by k/wins, except a pin/audit note, which keeps its score
    (it names the paper: benign). -> (score, why, folded)."""
    k = REPEAT_K if k is None else k
    wins[best] += 1
    if wins[best] <= k:
        return sc, why, False
    if not (pin and fold):
        sc *= k / wins[best]
    mark = f"[repeat winner x{wins[best]}, " + ("folded" if fold else "score damped") + (", pin note keeps its score" if pin and fold else "") + "]"
    return sc, f"{why[:240]} {mark}", bool(fold)


TOP_N = 10  # matches per note saved next to the sweep's TSV, so two sweeps can be compared row by row


SKIP_PAPERS = paths.ROOT / "principia" / "data" / "prior_skip.default.json"


@functools.lru_cache(maxsize=1)
def skip_papers() -> "tuple[tuple[str, re.Pattern[str], re.Pattern[str] | None, float], ...]":
    """Down-weight rules for known false positives (#620), as data: (name, citation regex, matched-snippet regex or None,
    score factor). A rule with a snippet regex fires only on that boilerplate, not on the paper's other matches."""
    return tuple((r["name"], re.compile(r["paper"], re.I), re.compile(r["why"], re.I) if r.get("why") else None,
                  float(r["factor"])) for r in json.loads(SKIP_PAPERS.read_text()))


def downweight(citation: str, why: "list[str]") -> "tuple[float, str]":
    """-> (score factor, rule name) of the first matching skip_papers rule; (1.0, "") when none matches."""
    for name, paper, snippet, factor in skip_papers():
        if paper.search(citation) and (snippet is None or any(snippet.search(w) for w in why[:1])):
            return factor, name
    return 1.0, ""


def _reweigh(rows: list) -> list:
    """Prior rows with the down-weights applied, best first again."""
    out = []
    for r, sc, why in rows:
        f, name = downweight(r.get("citation", ""), why or [])
        if name:
            why = [f"[down-weight: {name}] {why[0] if why else ''}", *why[1:]]
        out.append((r, sc * f, why))
    return sorted(out, key=lambda x: -x[1])


def rank_note(text, prior_fn=None, jargon=True, ontopic=False, dropped=None, lit_only=True, min_sig=0, boost=False,
              top=None, drop_numwords=False, recs=None):
    """-> (score, best_paper, link, why, second_paper, second_score, pass).

    Two passes: the raw text, and the text with project terms swapped for outside terms (principia/jargon.py,
    from docs/ROSETTA.md); the better top score wins per note. pass is "raw" or "jargon"; when jargon wins, `why`
    ends with the substitutions used. No substitution found: one pass only.
    top: a list that receives the winning pass's first TOP_N record ids (child ids included).
    recs: a list that receives the best and second matched records (for the full-text columns)."""
    from principia import corpus, unified
    base = prior_fn or ((lambda t, n: corpus.unified_prior(t, n, lit_only=lit_only, min_sig=min_sig, **({"drop_numwords": True} if drop_numwords else {}))) if unified.engine() == "unified"
                        else (lambda t, n: corpus.prior(t, n, min_sig=min_sig)))
    if ontopic:  # ask for more rows, drop off-topic papers (Collatz-Wielandt, tensor spectra), keep the top 2 of the rest
        from principia import ontopic as ot

        def fn(t, n):
            rows, c, cl = base(t, max(8, n + 4))
            keep = [x for x in rows if not ot.off_sense_record(x[0]) and not ot.non_collatz_source(x[0])]
            if dropped is not None:
                dropped.extend((x[0].get("citation", ""), corpus.link(x[0]), x[1]) for x in rows if x not in keep)
            return keep[:n], c, cl
    else:
        fn = base
    k = 2 if top is None else TOP_N
    rows, _consts, _claims = fn(text, k)
    rows = _reweigh(rows)
    won, subs = "raw", []
    if jargon:
        from principia import jargon as jg
        t2, subs = jg.translate(text)
        if subs:
            rows2, _c, _cl = fn(t2, k)
            rows2 = _reweigh(rows2)
            if rows2 and (not rows or rows2[0][1] > rows[0][1]):
                rows, won = rows2, "jargon"
    if not rows:
        return 0.0, "", "", "", "", 0.0, "raw"
    if top is not None:
        top.extend(str(x[0].get("key") or "") for x in rows[:TOP_N])
    r, sc, why = rows[0]
    s2 = rows[1] if len(rows) > 1 else None
    if recs is not None:
        recs.extend([r, s2[0] if s2 else None])
    w = why[0] if why else ""
    bf, btags = boosts(text, why) if boost else (1.0, [])
    sc = sc * bf
    if btags:
        w = f"[boost: {'+'.join(btags)}] {w}"
    if won == "jargon":
        w = f"{w[:140]} [jargon: {'; '.join(subs)[:90]}]"
    from principia import ontopic as ot
    if ot.audit_of(text, r.get("citation", "")):  # a pin/audit note of the very paper it matches: mark, so a judge skips it
        w = f"[audit of this paper: the note pins it] {w}"
    return (sc, r.get("citation", ""), corpus.link(r), w,
            s2[0].get("citation", "") if s2 else "", s2[1] if s2 else 0.0, won)


def rank_pairs(text, prior_fn, jargon=True, ontopic=True, boost=False):
    """{paper link: (score, why list, pass)}: the score each of a note's top matches gets, the better of the raw and jargon passes,
    with the boosts when asked. The eval (tools/prior_eval.py) scores a judged note+paper pair with it even when the paper
    is no longer the note's top match; rank_note picks the top of the same rows."""
    from principia import corpus, jargon as jg, ontopic as ot
    out = {}
    texts = [(text, "raw")]
    if jargon:
        t2, subs = jg.translate(text)
        if subs:
            texts.append((t2, "jargon"))
    bf, tags = boosts(text, None) if boost else (1.0, [])
    for t, name in texts:
        rows, _c, _cl = prior_fn(t, 8)
        for r, sc, why in _reweigh(rows):
            if ontopic and (ot.off_sense_record(r) or ot.non_collatz_source(r)):
                continue
            f = bf * (STMT_BOOST if boost and any("~ statement:" in w for w in why) else 1.0)
            link = corpus.link(r)
            if link not in out or sc * f > out[link][0]:
                out[link] = (sc * f, why, name)
    return out


def wanted(author, authors):
    return authors == "all" or (authors == "mali") == (author == "mali")


def append_rows(path, rows):
    new = not os.path.exists(path) or os.path.getsize(path) == 0
    if not new:
        _upgrade_header(path)
    with open(path, "a") as f:
        if new:
            f.write("\t".join(COLS) + "\n")
        if rows:
            f.write(tsv(rows).split("\n", 1)[1])


def _upgrade_header(path: str) -> None:
    """An older candidates file lacks the newest columns (all added at the end): extend its header so that appended values
    are read by name. Its old rows stay as they are and read back with those columns empty."""
    with open(path) as f:
        head = f.readline().rstrip("\n").split("\t")
        if len(head) >= len(COLS) or head != COLS[: len(head)]:
            return
        rest = f.read()
    tmp = f"{path}.tmp"
    with open(tmp, "w") as f:
        f.write("\t".join(COLS) + "\n" + rest)
    os.replace(tmp, path)


def top_path(tsv_path):
    return f"{tsv_path}.top{TOP_N}.jsonl"


def _rank_one(n, body_fn, retry, prior_fn, jargon, ontopic, lit_only=True):  # sweep: min_sig and boosts are on
    """Fetch and rank one note (runs in a worker process when --workers > 1). -> result tuple, or the exception."""
    try:
        text = with_retry(body_fn or fetch_body, n["id"], **retry)
        drop, top, recs = [], [], []
        out = rank_note(text, prior_fn, jargon, ontopic, drop, lit_only, min_sig=MIN_SIG, boost=True, top=top,
                        drop_numwords=True, recs=recs)
        from principia import corpus, prior_fulltext as pf
        r1, r2 = (recs + [None, None])[:2]
        where = (pf.locate(r1) if r1 else "none", pf.locate(r2) if r2 else "none", corpus.link(r2) if r2 else "")
        return out + (drop, is_pin(text), top, where)
    except Exception as e:  # noqa: BLE001
        return e


def sweep(since=None, since_last=True, min_score=DEFAULT_MIN, authors="all", state_path=None, search=None,
          body_fn=None, prior_fn=None, now=None, tsv_path=None, progress=25, waits=None, sleep=None, clock=None, order=None, only_listed=False, jargon=True, ontopic=False, dropped=None, workers=1, wins_out=None, lit_only=True, limit=None, stats=None):
    """Return (rows_over_threshold, n_swept, scores, new_state).

    With tsv_path the sweep is incremental: after every note its candidate row is appended to that TSV and the
    state file (processed ids; `last` stays at the run's start until it finishes) is rewritten atomically, so an
    interrupted run loses nothing and a re-run skips the done notes. A note that still fails after the retries is
    recorded in state["skipped"] (id + reason) and the sweep goes on; the next run tries it again.
    limit: rank only the newest `limit` new notes (stats["listed"] gets the full count)."""
    st = load_state(state_path)
    run = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime(now or time.time()))  # marks every row this run writes (#620)
    if since_last and not since:
        since = st["last"] or iso((now or time.time()) * 1000 - FIRST_RUN_HOURS * 3600e3)
    seen = set(st["swept"]) if since_last else set()
    retry = {k: v for k, v in dict(waits=waits, sleep=sleep).items() if v is not None}
    notes = [n for n in list_notes(since, search, **retry) if n.get("id") not in seen and wanted(n.get("author"), authors)]
    if order:  # priority list of note ids: listed notes first, in list order; the rest after (oldest first) unless only_listed
        rank = {nid: i for i, nid in enumerate(order)}
        notes = [n for n in notes if not only_listed or n.get('id') in rank]
        notes.sort(key=lambda n: (rank.get(n.get('id'), len(rank)), n.get('created_at') or 0))
    from principia import prior_fulltext as pf
    digests = [n for n in notes if pf.is_digest_note(n.get("author"), n.get("title"))]
    if digests:  # our own sweep digests quote the papers they report on (#604): never ranked, counted as done
        notes = [n for n in notes if n not in digests]
    if stats is not None:
        stats["listed"] = len(notes)
        stats["digests"] = [n["id"] for n in digests]
    if limit and len(notes) > limit:  # a bounded run (the nightly digest): the newest `limit` notes only
        notes = notes[-limit:]
    rows, scores, skipped, done = [], [], [], set(seen) | {n["id"] for n in digests}
    created = {n["id"]: n.get("created_at") or 0 for n in notes + digests}
    wins = collections.Counter(st.get("wins") or {}) if since_last else collections.Counter()  # best paper -> notes it topped over min_score; kept in the state file until the sweep finishes, so a resumed run keeps damping
    t0, clock = (clock or time.time)(), clock or time.time
    job = functools.partial(_rank_one, body_fn=body_fn, retry=retry, prior_fn=prior_fn, jargon=jargon, ontopic=ontopic,
                            lit_only=lit_only)
    pool = None
    if workers > 1 and len(notes) > workers:  # body_fn, prior_fn and retry must pickle; each worker opens its own index
        pool = pool_context().Pool(workers)
        results = pool.imap(job, notes, chunksize=1)
    else:
        results = map(job, notes)
    def checkpoint():
        if tsv_path and since_last:
            save_state(dict(st, swept=trim_swept(done, created), skipped=skipped, wins=dict(wins)), state_path)

    try:
        for k, (n, res) in enumerate(zip(notes, results), 1):
            try:
                if isinstance(res, Exception):
                    raise res
                sc, best, lnk, why, second, sc2, won, drop, pin, top, where = res
                if dropped is not None:
                    dropped.extend(drop)
            except Exception as e:  # noqa: BLE001
                skipped.append({"note": n["id"], "created_at": n.get("created_at") or 0, "reason": f"{type(e).__name__}: {e}"[:200]})
                print(f"  skipped {n['id']}: {skipped[-1]['reason']}", file=sys.stderr)
            else:
                if sc >= min_score and best:  # one paper winning for many unrelated notes is a symptom, not evidence
                    sc, why, _ = apply_repeat(wins, best, sc, why, pin)
                scores.append(sc)
                done.add(n["id"])
                if tsv_path:  # every ranked note, over the threshold or not
                    with open(top_path(tsv_path), "a") as f:
                        f.write(json.dumps({"note": n["id"], "pass": won, "top": top, "run": run}) + "\n")
                if sc >= min_score:
                    row = dict(note=n["id"], author=n.get("author") or "", title=(n.get("title") or "")[:120],
                               score=round(sc, 1), best_paper=best[:140], link=lnk, why=why[:300],
                               second_paper=second[:140], second_score=round(sc2, 1), second_link=where[2], text1=where[0], text2=where[1],
                               **{"pass": won, "run": run})
                    rows.append(row)
                    if tsv_path:
                        append_rows(tsv_path, [row])
            if k % SAVE_EVERY == 0 or k == len(notes):
                checkpoint()
            if progress and (k % progress == 0 or k == len(notes)):
                el = clock() - t0
                eta = el / k * (len(notes) - k)
                print(f"  sweep {k}/{len(notes)} notes, {el:.0f}s elapsed, ETA {eta:.0f}s", file=sys.stderr)
    except BaseException:  # ^C or a crash between the periodic saves: the TSV rows are already on disk, so keep the state in step
        checkpoint()
        raise
    if pool:
        pool.close()
        pool.join()
    if wins_out is not None:
        wins_out.update(wins)
    rows.sort(key=lambda r: -r["score"])
    last = max([n.get("created_at") or 0 for n in notes] + [0])
    if skipped:  # keep the high-water mark below the first failure so the next run fetches it again
        last = min(last, min(x["created_at"] for x in skipped) - 1)
    new = {"last": iso(last) if last > 0 else st["last"], "swept": trim_swept(done, created), "skipped": skipped, "wins": {}}
    if not last and not st["last"]:
        new["last"] = since
    return rows, len(notes) - len(skipped), scores, new


def repeat_footer(wins, top=5):
    """One line: the papers that topped the most notes this run ('repeat winners', a hubness symptom), with counts."""
    best = [(p, c) for p, c in sorted(wins.items(), key=lambda kv: (-kv[1], kv[0])) if c >= 2][:top]
    if not best:
        return "repeat winners: none (no paper topped two notes)"
    return "repeat winners: " + "; ".join(f"{p[:60]} x{c}" for p, c in best) + f" (folded past {REPEAT_K} notes)"


def folded_lines(wins):
    """One line per paper that topped more than REPEAT_K notes: the hits past the K-th, kept in the TSV (marked) but not listed."""
    return [f"  {p[:80]}: +{c - REPEAT_K} more notes" for p, c in sorted(wins.items(), key=lambda kv: (-kv[1], kv[0])) if c > REPEAT_K]


def tsv(rows):
    clean = lambda v: str(v).replace("\t", " ").replace("\n", " ")  # noqa: E731
    return "\n".join(["\t".join(COLS)] + ["\t".join(clean(r.get(c, "")) for c in COLS) for r in rows]) + "\n"


def main(argv):
    o = dict(workers=1, since=None, since_last=False, min_score=DEFAULT_MIN, authors="all", out=None, order=None, only=False, jargon=True, ontopic=True, show=False, lit_only=True, fetch=True, dry=False, fetch_limit=30)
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
            o["workers"] = max(1, min(4, int(next(it, 1))))  # shared CPU: at most 4
        elif a == "--jargon":
            o["jargon"] = next(it, "on") != "off"
        elif a == "--with-project":
            o["lit_only"] = False
        elif a == "--keep-offtopic":
            o["ontopic"] = False
        elif a == "--show-filtered":
            o["show"] = True
        elif a == "--fetch-fulltext":
            o["only_fetch"] = True
        elif a == "--dry-run":
            o["dry"] = True
        elif a == "--no-fetch":
            o["fetch"] = False
        elif a == "--fetch-limit":
            o["fetch_limit"] = int(next(it, 30))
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
    if o.get("only_fetch"):  # no sweep: resolve full text for an existing candidates TSV, fetch what is open, list the rest
        from principia import prior_fulltext as pf
        res = pf.fulltext_pass(out, fetch=True, dry_run=o["dry"], limit=o["fetch_limit"])
        print(f"{len(res['rows'])} candidate row(s); {res['total_missing']} record(s) lacked full text, {res['fetched']} fetched, "
              f"{sum(pf.is_paper_link(it['link']) for it in res['missing'])} paper(s) left ({pf.fetch_list_path()})")
        for line in pf.need_lines(res["missing"], shown=len(res["missing"])):
            print(line)
        return 0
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
    shown = [r for r in rows if "folded" not in r["why"]]
    for r in shown[:10]:
        print(f"[{r['score']:5.1f}] {r['note']} @{r['author']} {r['title'][:50]} -> {r['best_paper'][:60]} "
              f"| {r['link']} (2nd: {r['second_paper'][:30]} {r['second_score']})")
    if o["fetch"] and os.path.exists(out):
        from principia import prior_fulltext as pf
        res = pf.fulltext_pass(out, fetch=True, dry_run=o["dry"], limit=o["fetch_limit"])
        print(f"full text: {len(res['rows']) - sum(1 for r in res['rows'] if r['text1'] == 'none')} of {len(res['rows'])} best papers have it locally; "
              f"{res['total_missing']} record(s) lacked it, {res['fetched']} fetched, "
              f"{sum(pf.is_paper_link(it['link']) for it in res['missing'])} paper(s) left for you ({pf.fetch_list_path()})")
        for line in pf.need_lines(res["missing"]):
            print(line)
    print(repeat_footer(wins))
    fl = folded_lines(wins)
    if fl:
        print(f"folded ({sum(1 for r in rows if 'folded' in r['why'])} per-note rows kept in the TSV, marked [repeat winner ... folded]):")
        print("\n".join(fl))
    if o["show"] or dropped:
        import collections
        cnt = collections.Counter((c, l) for c, l, _ in dropped)
        print(f"off-topic filter: {len(cnt)} paper(s) dropped from matches ({len(dropped)} note-hits)" + ("" if o["show"] else "; --show-filtered lists them"))
        for (c, l), k in (cnt.most_common() if o["show"] else []):
            print(f"  x{k} {c[:90]} | {l}")
    return 0
