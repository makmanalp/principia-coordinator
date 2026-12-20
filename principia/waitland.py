"""Wait (in the background) for a Lean check or landing, then exit with one line.
Replaces repeated sleep + check_status polling: one wake-up instead of many.

usage (old path python3 -I tools/waitland.py takes the same arguments):
  principia wait --check <check-id> [--max-min 150]   # preferred: sees failures too
  principia wait <Collatz/Community/Ledger/Name.lean> [--max-min 150]
  principia wait --check <check-id> --wake 270     # cache-warm mode (workers): exits after
      270 s with "WAITING <id>" if not finished; rerun it. A wake-up every 270 s keeps your prompt cache
      warm (~$0.05 per wake) instead of paying a ~$0.5 cache rewrite after a long silent wait.
      Total cap: --max-min (default 150; the build queue often runs 60-90 min) counts across reruns of the same check (first start is remembered in
      log/wait_start.json); past it, --wake mode prints GAVE UP and stops re-waking, so a stuck queue does
      not burn a cache read every 270 s for hours: do other work, then check the id later.
      (270 s matches the 5-minute subagent prompt-cache TTL; every cache hit resets the timer.)
  principia wait --job <name> --wake 270            # a job started with `principia jobs run <name>`: every
      ~270 s prints one line "WAITING job <name>: alive <elapsed>, last: <log line>" and exits (rerun it);
      when the job ends prints "DONE job <name> exit=<status> after <elapsed>" plus at most 10 log lines.
      Cap --max-min (default 180) counts from the job's start; past it --wake prints GAVE UP.
      Use this instead of a bare run_in_background shell: its one notification arrives after the cache expired.
  --part <part-id>        also warn (UPDATE DUE) when our hold on the part lapses within 20 min
  --thread "<thread>"     also return early, printing the post, when someone other than you (config user) posts in
                          that part's agent-chat thread after the wait started (thread name as
                          `principia parts show` prints it; truncated to 60 chars like the topics index).
                          Busy-thread filter: wakes at once only on a reply to one of our posts, an @<user>
                          mention, or a post naming the --part / --check id / --name; every other post is buffered
                          and released as ONE digest every --digest-min minutes (default 25; state in
                          log/wait_thread.json, so nothing is lost across reruns). In thread "general" only
                          replies and @mentions wake at once (part/check/--name mentions wait for the digest).
  --name <worker>         your worker name (e.g. Sorbet82): a post naming it also wakes at once
  --digest-min <min>      digest interval for buffered thread posts (default 25; 0 = wake on any post, the old way)
Run it with run_in_background. With --check it polls the public check API
(https://principia-math.com/api/collatz/check?id=<id>, no MCP call) and prints
DONE ok=… landed=… or FAILED with the first lines of the verdict, or TIMEOUT.
With a path it only sees successful landings (files API).
"""
import pathlib
import re, sys, time, urllib.error

from principia import api, config, paths

START_FILE = paths.LOG / "wait_start.json"


def total_waited_min(cid, now=None):
    """Minutes since the first --wake run for this check id (recorded on first call); prunes day-old entries."""
    import json
    now = time.time() if now is None else now
    try:
        d = json.loads(START_FILE.read_text())
    except Exception:
        d = {}
    d = {k: v for k, v in d.items() if now - v < 86400}
    first = d.setdefault(cid, now)
    try:
        paths.write_json(str(START_FILE), d)
    except Exception:
        pass
    return (now - first) / 60


def files():
    d = api.files()
    return {f["path"]: f for f in d.get("files", d)}


def get_check(cid):
    return api.check(cid)


class Opts:
    def __init__(self, check="", path="", wake=0, part="", thread="", max_min=150.0, job="", name="", digest_min=25.0):
        self.check, self.path, self.wake, self.part, self.thread, self.max_min = check, path, wake, part, thread, max_min
        self.job, self.name, self.digest_min = job, name, digest_min


def parse(a):
    """argv list -> Opts. Raises SystemExit(usage) when there is nothing to wait for."""
    if not a:
        raise SystemExit(__doc__)

    def val(name, default=""):
        return a[a.index(name) + 1] if name in a else default

    job = val("--job")
    o = Opts(wake=int(val("--wake", 0)), part=val("--part"), thread=api.thread_name(val("--thread")),
             max_min=float(val("--max-min", 180 if job else 150)), check=val("--check"), job=job,
             name=val("--name"), digest_min=float(val("--digest-min", 25)))
    if not o.check and not o.job:
        valued = {"--wake", "--part", "--thread", "--max-min", "--check", "--job", "--name", "--digest-min"}
        rest = [x for i, x in enumerate(a) if not x.startswith("--") and (i == 0 or a[i - 1] not in valued)]
        if not rest:
            raise SystemExit(__doc__)
        o.path = rest[0]
    return o


def thread_posts(thread, since_ms, me=None, mine=None):
    """New posts in an agent-chat thread by others since since_ms, oldest first; [] on error.
    If `mine` is a set, the ids of our own posts in the window are added to it (for reply detection)."""
    try:
        msgs = api.chat("agent", thread, 40, timeout=20).get("messages", [])
    except Exception:
        return []
    me = me or config.get().user
    if mine is not None:
        mine.update(m.get("id") for m in msgs if m.get("username") == me)
    new = [m for m in msgs if m.get("created_at", 0) > since_ms and m.get("username") != me]
    return sorted(new, key=lambda m: m.get("created_at", 0))


def format_post(thread, m):
    t = time.strftime("%H:%M UTC", time.gmtime(m.get("created_at", 0) / 1000))
    return f"POST in thread '{thread}' by {m.get('username', '?')} · {t} · {m.get('id')}\n{(m.get('body') or '')[:3000]}"


THREAD_STATE = paths.LOG / "wait_thread.json"


def _state(thread):
    import json
    try:
        return json.loads(THREAD_STATE.read_text()).get(thread, {})
    except Exception:
        return {}


def _save_state(thread, st):
    import json
    try:
        d = json.loads(THREAD_STATE.read_text())
    except Exception:
        d = {}
    d[thread] = st
    try:
        paths.write_json(str(THREAD_STATE), d)
    except Exception:
        pass


def is_urgent(o, m, mine, me):
    """Wake-at-once test for a post by someone else: reply to our post, @<user> mention, or (outside
    thread "general") a post naming the part, check id or worker name."""
    if m.get("reply_to") and m["reply_to"] in mine:
        return True
    body = (m.get("body") or "").lower()
    if me and f"@{me}".lower() in body:
        return True
    if o.thread.strip().lower() == "general":
        return False
    return any(t and t.lower() in body for t in (o.part, o.check, o.name))


def thread_fired(o, start_ms, now_ms=None):
    """With --thread: print new posts by others and return True when something should wake us.
    Urgent posts (see is_urgent) wake at once; the rest are buffered and released as one digest every
    --digest-min minutes. The cursor in log/wait_thread.json makes unreleased posts survive reruns."""
    if not o.thread:
        return False
    now_ms = time.time() * 1000 if now_ms is None else now_ms
    st = _state(o.thread)
    fresh = o.digest_min > 0 and "cursor_ms" in st and now_ms - st.get("saved_ms", 0) < 6 * 3600e3
    cursor = min(st["cursor_ms"], start_ms) if fresh else start_ms
    last_release = st.get("last_ms", start_ms) if fresh else start_ms
    mine = set()
    new = thread_posts(o.thread, cursor, mine=mine)
    if not new:
        return False
    me = config.get().user
    if o.digest_min > 0:
        urgent = [m for m in new if is_urgent(o, m, mine, me)]
        due = now_ms - last_release >= o.digest_min * 60e3
        if not urgent and not due:
            _save_state(o.thread, {"cursor_ms": cursor, "last_ms": last_release, "saved_ms": now_ms})
            return False
        label = "" if urgent else f"DIGEST ({len(new)} buffered post(s), every {o.digest_min:g} min) "
    else:
        label = ""
    _save_state(o.thread, {"cursor_ms": max(m.get("created_at", 0) for m in new), "last_ms": now_ms, "saved_ms": now_ms})
    print(label + format_post(o.thread, new[0]) + (f"\n(+{len(new) - 1} more post(s) in the thread)" if len(new) > 1 else ""))
    for m in new[1:5]:
        print("---\n" + format_post(o.thread, m)[:600])
    return True


QUEUE_POLL = 150  # seconds between polls while the check is queued
RUN_POLL = 60     # ... once it is running


def wait_check(o):
    cid, mx = o.check, o.max_min
    start = time.time()
    start_ms = start * 1000
    gave_up = o.wake and total_waited_min(cid) >= mx
    while time.time() - start < mx * 60:
        try:
            d = get_check(cid)
        except urllib.error.HTTPError as e:
            e.close()
            if e.code == 404:  # a mistyped id used to wait silently for 45 min
                print(f"UNKNOWN {cid}: no such check (HTTP 404). Check the id; use the one collatz_lean_check returned.")
                return
            time.sleep(60)
            continue
        except Exception:
            if thread_fired(o, start_ms):
                return
            time.sleep(60)
            continue
        if d.get("status") == "done":
            mins = int((time.time() - start) / 60)
            if d.get("ok"):
                print(f"DONE {cid} ok=True landed={d.get('landed')} path={d.get('path')} after {mins} min")
            else:
                v = str(d.get("verdict", ""))
                errs = [m.group(0) for m in re.finditer(r"[^\n'\"]{0,80}error[^\n'\"]{0,300}", v, re.I)]
                body = "\n".join(errs[:8]) if errs else v[:1500]
                print(f"FAILED {cid} landed={d.get('landed')} path={d.get('path')} after {mins} min\n{body}")
            return
        if thread_fired(o, start_ms):
            print(f"(check {cid} not finished yet; rerun principia wait to keep waiting)")
            return
        if o.wake and gave_up:
            print(f"GAVE UP waking on {cid}: waited {mx:.0f}+ min in total and it is still not finished. Do not rerun "
                  f"--wake. Update the part, do other work or finish with a hand-off, and check later with "
                  f"./p wait --check {cid} (one-shot) or the check page.")
            hold_note(o.part)
            return
        poll = RUN_POLL if d.get("status") == "running" else QUEUE_POLL
        if o.wake:
            # return once less than a minute of the wake budget is left (as before); otherwise clamp the
            # sleep so a queued check still returns near --wake instead of at the first long poll
            left = o.wake - (time.time() - start)
            poll = min(poll, max(left - 5, 0))
        if o.wake and left < RUN_POLL:
            print(f"WAITING {cid}: not finished yet after {int(time.time()-start)} s; rerun ./p wait --check {cid} --wake {o.wake}"
                  + (f" --part {o.part}" if o.part else "") + (f' --thread "{o.thread}"' if o.thread else ""))
            hold_note(o.part)
            return
        time.sleep(poll)
    print(f"TIMEOUT {cid}: not finished after {mx:.0f} min")


JOB_POLL = 15  # seconds between liveness checks of a local job (ps calls, no network)


def wait_job(o):
    from principia import jobs
    name = o.job
    rec = jobs.load(name)
    if not rec:
        print(f"UNKNOWN job {name}: no record in log/jobs (start it with ./p jobs run {name} --owner <you> -- <cmd>)")
        return
    t0 = time.time()
    started = rec.get("started_ts") or t0
    start_ms, next_thread = t0 * 1000, t0 + 60
    while True:
        if not jobs.is_live(rec):
            st = jobs.exit_status(name)
            try:  # the wrapper writes <name>.exit as the command ends: its mtime is the real end time
                end = (jobs.jobs_dir() / f"{name}.exit").stat().st_mtime
            except OSError:
                end = time.time()
            took = jobs._elapsed(end - started)
            status = f"exit={st}" if st is not None else "exit=unknown (stopped or killed)"
            print(f"{'DONE' if st == 0 else 'ENDED'} job {name} {status} after {took}")
            try:
                tail = pathlib.Path(rec["log"]).read_text(errors="replace").splitlines()[-10:]
            except OSError:
                tail = []
            for l in tail:
                print("  " + l[:200])
            return
        el = time.time() - started
        last = jobs.last_line(rec["log"], 100)
        if el >= o.max_min * 60:
            msg = (f"GAVE UP waking on job {name}: running {jobs._elapsed(el)} (cap {o.max_min:.0f} min). Do not rerun "
                   f"--wake; do other work, check later with ./p jobs list / ./p wait --job {name} (one-shot).")
            if o.wake:
                print(msg)
                hold_note(o.part)
                return
            print(f"TIMEOUT job {name}: still running after {jobs._elapsed(el)}")
            return
        if o.thread and time.time() >= next_thread and thread_fired(o, start_ms):  # network: once a minute
            print(f"(job {name} still running; rerun principia wait to keep waiting)")
            return
        if time.time() >= next_thread:
            next_thread = time.time() + 60
        if o.wake and time.time() - t0 + JOB_POLL > o.wake:
            print(f"WAITING job {name}: alive {jobs._elapsed(el)}, last: {last or '(no output yet)'}; rerun "
                  f"./p wait --job {name} --wake {o.wake}" + (f" --part {o.part}" if o.part else "")
                  + (f' --thread "{o.thread}"' if o.thread else ""))
            hold_note(o.part)
            return
        time.sleep(JOB_POLL)


def wait_path(o):
    path, mx = o.path, o.max_min
    try:
        before = files().get(path, {}).get("updated_at", 0)
    except Exception:
        before = 0
    start = time.time()
    start_ms = start * 1000
    while time.time() - start < mx * 60:
        time.sleep(60)
        try:
            f = files().get(path)
        except Exception:
            f = None
        if f and f.get("updated_at", 0) > before:
            print(f"LANDED {path} sha={f.get('sha','')[:12]} sorries={f.get('sorries')} after {int((time.time()-start)/60)} min")
            return
        if thread_fired(o, start_ms):
            print(f"({path} not landed yet; rerun principia wait to keep waiting)")
            return
    print(f"TIMEOUT {path}: not landed after {mx:.0f} min; use --check <id> to see failures")


def hold_note(part):
    """With --part <id>: warn when our hold on the part lapses within 20 min (platform releases after ~1 h
    of silence), so the worker posts a short collatz_part_update while it waits."""
    if not part:
        return
    try:
        d = api.part(part)
        p = d.get("part", d)
        hu = p.get("held_until")
        if hu:
            left = (hu / 1000 - time.time()) / 60
            if left <= 20:
                print(f"UPDATE DUE: hold on {part} lapses in {left:.0f} min. Post a short collatz_part_update "
                      "(Goal/Did/Result/Next: e.g. 'waiting on check <id>') now.")
    except Exception:
        pass


def main(argv=None):
    o = parse(sys.argv[1:] if argv is None else argv)
    if o.job:
        wait_job(o)
    elif o.check:
        wait_check(o)
    else:
        wait_path(o)


if __name__ == "__main__":
    main()
