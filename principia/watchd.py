"""watchd: a never-exiting poller that writes events to log/inbox.jsonl (prototype of the watcher v2).

Unlike `principia watch`, it does not exit to wake anybody: it only appends one JSON line per event,
{"ts": <unix s>, "kind": ..., "urgent": bool, "text": ...}, and the waker (`principia inbox --wait`) decides when
a human or the coordinator hears about it. One process, one poller, one writer of its own state files
(log/watchd_state.json, log/watchd_parts_state.json), so it can be tested next to a running `principia watch`.

It reuses the existing watchers: chat via watch.check() in this process, parts via a child `parts watch`
(re-launched whenever it exits), queue via watchall.queue_stuck().

Wake policy comes from log/mode, re-read on every poll: "day" (default), "night", "sleep".
  day    human chat, @user, maintainers, steer, our parts/PICKUP/cites, hold expiry, queue stuck;
         actionable open parts only while the flag file log/want-parts exists (else routine, counted in the digest)
  night  day minus maintainers and non-@user human chat, minus actionable parts
  sleep  only a human instruction / @user mention and hold expiry
Usage: every 15 min a routine "usage" line (./p usage now, one line, running workers); URGENT once when the estimate
crosses 90% / 97%, or once per snapshot older than 12 h while workers run. Duet threads (config duet_threads): URGENT
once per post when the latest one is not from "Claude Code" (not in sleep mode): after 20 min if it says it is waiting
for a job, after 45 min otherwise, after 3 h if work is under way ("Meanwhile", "back on", "Now porting", "queued") after its last request for a job.

Everything else is stored as routine (urgent=false) and shows up as counts in `principia inbox`.

Resources: every minute it also checks free disk (< 1 GB on the repo volume) and swap used (> 6 GB, from
`sysctl vm.swapusage` or /proc/meminfo) and writes an URGENT "resource" event, at most once per 15 min per kind.

usage: principia watchd [--chat-every 60] [--queue-every 300] [--once]     (--once: one poll round, for tests)
Only one daemon runs at a time (log/watchd.pid). SIGTERM stops it cleanly.
"""
import json, os, re, signal, subprocess, sys, time
from pathlib import Path

from principia import config, flags, guard, paths, usage, watch, watchall

INBOX = paths.LOG / "inbox.jsonl"
MODE_FILE = paths.LOG / "mode"
WANT_PARTS = paths.LOG / "want-parts"  # touch it to be woken for new actionable open parts (day mode)
PIDFILE = paths.LOG / "watchd.pid"
STATE = paths.LOG / "watchd_state.json"
MODES = ("day", "night", "sleep")
SWAP_ALERT_GB = 6.0
DISK_ALERT_GB = guard.MIN_FREE_GB
ALERT_EVERY = 900  # s between two alerts of one kind
DUET_IDLE_S = 20 * 60  # a Duet post asking for a job, this old: it is waiting for one
DUET_QUIET_S = 45 * 60  # any other Duet post, this old with nothing after it: probably waiting too
DUET_STALE_S = 3 * 3600  # even a "busy" Duet post, this old with nothing after it: the session may have stopped
# Clauses that say the Duet is busy (backlog #573: 4 false alerts in a morning). "I'll wait" and "nothing running" do not count.
DUET_ACTIVE = re.compile(
    r"\bmeanwhile\b|\bback on\b|\bnow working\b"
    r"|\bnow (?!waiting\b|idling\b|standing\b|nothing\b|pending\b)\w+ing\b"
    r"|\bI[’']ll\b(?! (?:wait|await|stand|hold|idle|be (?:here|waiting|idle)))"
    r"|\bstarting\b[^.!?\n]{0,60}\bnow\b"
    r"|(?<!nothing )(?<!nothing is )(?<!none )(?<!no checks )(?<!not )\b(?:queued|running)\b",
    re.I,
)
DUET_WAITING = re.compile(r"\b(?:waiting for|ready for)\b[^.!?\n]{0,20}\bjob\b", re.I)
_last_alert = {}
STALE_AFTER = 15 * 60  # s without a successful poll of a source before it counts as stale
HEALTH = paths.LOG / "watchd_health.json"  # {"sources": {name: {"ok": ts, "err": str|None, "alerted": bool}}}
SOURCES = ("agent chat", "human chat", "holds", "parts", "queue")
_errs = {}  # (source, message) -> [count, first ts, last count emitted]
ERR_EMIT_AT = (1, 5, 25, 100, 500)  # occurrence counts at which a repeated error is emitted again


def read_mode():
    try:
        m = MODE_FILE.read_text().strip().lower()
    except OSError:
        return "day"
    return m if m in MODES else "day"


def is_urgent(text, mode="day"):
    """Does this event wake the reader under the given mode?"""
    user = "@" + config.get().user
    if f"human chat: {config.get().user} ·" in text:  # the user's own human-chat post: never wake
        return False
    if "Joined this shared part:" in text:  # server join notices that list us as a co-holder: routine
        return False
    if mode == "sleep":
        return "HUMAN @" in text or user in text or "HOLD EXPIRING" in text
    if mode == "night":  # day minus maintainers (their posts and human chat) and non-@user human chat
        return user in text or any(m in text for m in watchall.URGENT if m not in ("human chat", "maintainer post"))
    return watchall.is_urgent(text) or ("actionable open part" in text and WANT_PARTS.exists())


def emit(kind, text, mode=None, urgent=None, path=None):
    """Append one event line to the inbox (single O_APPEND write, safe against concurrent readers)."""
    mode = mode or read_mode()
    if urgent is None:
        urgent = is_urgent(text, mode)
    line = json.dumps({"ts": int(time.time()), "kind": kind, "urgent": bool(urgent), "text": text}, ensure_ascii=False)
    with open(path or INBOX, "a") as f:
        f.write(line + "\n")
    return urgent


def swap_used_gb():
    """Swap in use in GB (macOS `sysctl vm.swapusage`, Linux /proc/meminfo), None if unknown."""
    try:
        if sys.platform == "darwin":
            out = subprocess.run(["sysctl", "-n", "vm.swapusage"], capture_output=True, text=True, timeout=10).stdout
            m = re.search(r"used\s*=\s*([\d.]+)([KMGT])", out)
            if not m:
                return None
            return float(m.group(1)) * {"K": 2 ** -20, "M": 2 ** -10, "G": 1, "T": 2 ** 10}[m.group(2)]
        info = dict(l.split(":", 1) for l in open("/proc/meminfo") if ":" in l)
        kb = int(info["SwapTotal"].split()[0]) - int(info["SwapFree"].split()[0])
        return kb / 2 ** 20
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        return None


def check_resources(now=None, path=None):
    """URGENT inbox events for low disk / heavy swap, rate-limited per kind. Returns the number emitted."""
    now = time.time() if now is None else now
    path = str(path or paths.ROOT)
    alerts = []
    try:
        free = guard.free_gb(path)
    except OSError:
        free = None
    if free is not None and free < DISK_ALERT_GB:
        alerts.append(("disk", f"URGENT: free disk {free:.2f} GB < {DISK_ALERT_GB:g} GB on {path}: stop or shrink "
                               f"jobs (`./p jobs list`), clear scratch; new jobs refuse to start"))
    sw = swap_used_gb()
    if sw is not None and sw > SWAP_ALERT_GB:
        alerts.append(("swap", f"URGENT: swap used {sw:.1f} GB > {SWAP_ALERT_GB:g} GB: a process is too big; "
                               f"check `./p jobs list` and stop the heaviest (chunk it instead)"))
    n = 0
    for kind, text in alerts:
        if now - _last_alert.get(kind, float("-inf")) >= ALERT_EVERY:
            _last_alert[kind] = now
            emit("resource", text, urgent=True)
            n += 1
    return n


def _hhmm(ts):
    return time.strftime("%H:%M UTC", time.gmtime(ts))


def _health_load(path=None):
    try:
        return json.loads(Path(path or HEALTH).read_text()).get("sources", {})
    except (OSError, ValueError, AttributeError):
        return {}


def _health_save(src, path=None):
    path = str(path or HEALTH)
    tmp = f"{path}.{os.getpid()}.tmp"  # pid-suffixed: two writers never share a tmp file
    with open(tmp, "w") as f:
        json.dump({"sources": src}, f)
    os.replace(tmp, path)


def record(source, ok, err=None, now=None):
    """Note one poll of `source`: success stamps its time, failure keeps the last error text."""
    now = time.time() if now is None else now
    src = _health_load()
    e = src.setdefault(source, {"ok": now, "err": None, "alerted": False})
    if ok:
        e["ok"] = max(e.get("ok", 0), now)
        e["err"] = None
    else:
        e["err"] = str(err)[:300]
    try:
        _health_save(src)
    except OSError:
        pass


def check_stale(now=None):
    """One urgent event per source that has had no success for STALE_AFTER s, one routine on recovery."""
    now = time.time() if now is None else now
    src = _health_load()
    n = 0
    for name, e in src.items():
        stale = now - e.get("ok", now) > STALE_AFTER
        if stale and not e.get("alerted"):
            e["alerted"] = True
            emit("stale", f"watcher: {name} stale since {_hhmm(e['ok'])} (last error: {e.get('err') or 'none'})", urgent=True)
            n += 1
        elif not stale and e.get("alerted"):
            e["alerted"] = False
            for k in [k for k in _errs if k[0] == name]:  # recovered for real: a later recurrence is news again
                del _errs[k]
            emit("stale", f"watcher: {name} recovered (last success {_hhmm(e['ok'])})", urgent=False)
            n += 1
    if n:
        try:
            _health_save(src)
        except OSError:
            pass
    return n


def stale_sources(now=None, path=None):
    """[(name, last ok ts, last error)] of sources stale right now, read from the health file."""
    now = time.time() if now is None else now
    return [(k, e.get("ok", now), e.get("err")) for k, e in sorted(_health_load(path).items())
            if now - e.get("ok", now) > STALE_AFTER]


def report_error(source, msg, now=None):
    """Emit a routine error event, deduped per (source, message): the first occurrence, then 'xN since HH:MM'
    at a few counts. Alternating errors of two sources no longer defeat the dedupe."""
    now = time.time() if now is None else now
    rec = _errs.setdefault((source, msg), [0, now, 0])
    rec[0] += 1
    if rec[0] in ERR_EMIT_AT and rec[0] > rec[2]:
        rec[2] = rec[0]
        emit("error", msg if rec[0] == 1 else f"{msg} (x{rec[0]} since {_hhmm(rec[1])})", urgent=False)


def _item_source(item):
    for key, src in (("[fetch error agent", "agent chat"), ("[fetch error human", "human chat"),
                     ("[hold check failed", "holds")):
        if item.startswith(key):
            return src
    return None


def check_usage(state, now=None):
    """Every usage.HEARTBEAT_S: one routine usage line, plus URGENT events on new threshold crossings or a stale
    snapshot while workers run. Returns the number of events emitted."""
    now = time.time() if now is None else now
    u = state.setdefault("usage", {})
    if now < u.get("next", 0):
        return 0
    u["next"] = now + usage.HEARTBEAT_S
    s = usage.status(now)
    loud = read_mode() != "sleep"
    emit("usage", "usage: " + usage.one_line(s), urgent=False)
    n = 1
    for name, est in (("weekly", s.weekly), ("fable", s.fable)):
        level = max((t for t in usage.ALERT_PCTS if est is not None and est >= t), default=0)
        key = f"level_{name}"
        if level > u.get(key, 0):
            if not loud:
                continue  # not recorded: still news after sleep
            emit("usage", f"URGENT: estimated {name} usage ~{est:.0f}% crossed {level}%: {usage.one_line(s)}; "
                          f"check the real meter and `./p usage record`", urgent=True)
            n += 1
        u[key] = level
    if s.age is not None and s.age > usage.STALE_SNAPSHOT_S and s.running and u.get("stale_snap") != s.snap_ts and loud:
        u["stale_snap"] = s.snap_ts
        emit("usage", f"URGENT: usage snapshot is {s.age / 3600:.0f} h old with {s.running} worker(s) running: "
                      f"ask the user for /usage, then `./p usage record`", urgent=True)
        n += 1
    return n


def duet_busy(body):
    """The last word wins: a work clause counts only after the last request for a job. Reports before "Waiting for the
    next job" often mention queued checks that are long finished. A bare "dry run" is nearly always such a report."""
    asked = max((m.end() for m in DUET_WAITING.finditer(body)), default=0)
    return bool(DUET_ACTIVE.search(body, asked))


def check_duet(state, now=None):
    """URGENT once per post: a Duet thread whose latest post is not the coordinator's ("via Claude Code"), says nothing
    of work under way, and is older than DUET_IDLE_S (asks for a job) or DUET_QUIET_S (anything else). Reads a thread
    only when the topics index (filled by the chat poll) shows a new post, and once more when the longer delay ends."""
    now = time.time() if now is None else now
    if read_mode() == "sleep":
        return 0
    seen = state.setdefault("duet_done", {})
    due = state.setdefault("duet_due", {})  # thread -> [topic last_at, when to read it again]
    n = 0
    for thread in config.get().duet_threads:
        last = watch.TOPICS.get(thread, {}).get("last_at", 0)
        if not last or seen.get(thread) == last or now - last / 1000 < DUET_IDLE_S:
            continue
        if thread in due and due[thread][0] == last and now < due[thread][1]:
            continue
        msgs = watch.fetch("agent", thread, 5)
        if not msgs:
            continue
        m = max(msgs, key=lambda x: x.get("created_at", 0))
        at = m.get("created_at", 0)
        if now - at / 1000 < DUET_IDLE_S:
            continue
        body = str(m.get("body") or "")
        ours = str(m.get("via") or "").startswith("Claude Code")
        active = duet_busy(body)
        if not ours and not active and not DUET_WAITING.search(body) and now - at / 1000 < DUET_QUIET_S:
            due[thread] = [last, at / 1000 + DUET_QUIET_S]
            continue
        if not ours and active and now - at / 1000 < DUET_STALE_S:
            due[thread] = [last, at / 1000 + DUET_STALE_S]  # busy: look again when it would count as stale
            continue
        seen[thread] = last
        if ours:
            continue
        alerted = state.setdefault("duet_alerted", {})
        if alerted.get(thread) == m.get("id"):
            continue  # the same post again (an edit bumped the topic)
        alerted[thread] = m.get("id")
        why = "busy post, then silent for 3 h: session may have stopped" if active else "waiting for a job"
        emit("duet", f"URGENT: Duet {thread} idle since {_hhmm(at / 1000)} ({why}): post {str(m.get('id'))[:8]}",
             urgent=True)
        n += 1
    return n


def poll_chat(state, now=None):
    """One chat/thread/hold-expiry poll via the existing watcher logic; events go to the inbox."""
    n = 0
    failed = {}
    items = watch.check(state)
    for item in items:
        if item.startswith("--- ["):
            kind = "hold" if "HOLD EXPIRING" in item else "chat"
            emit(kind, item[:4000])
            n += 1
        else:  # fetch errors / skipped-message warnings: routine, deduped
            failed.setdefault(_item_source(item), item)
            report_error(_item_source(item) or "chat", item, now)
    for s in ("agent chat", "human chat", "holds"):
        record(s, s not in failed, failed.get(s), now)
    while watch.DIGEST:
        emit("digest", watch.DIGEST.pop(0), urgent=False)
        n += 1
    try:
        n += check_duet(state, now)
    except Exception as e:  # a failed thread read is retried next poll
        report_error("agent chat", f"[duet check failed: {e!r}]", now)
    return n


def handle_parts_output(out):
    """Turn a finished `parts watch` child's output into events (summary lines are dropped)."""
    lines = [l for l in out.splitlines() if l.strip()]
    if any("actionable open part" in l for l in lines):  # header + change lines belong together
        emit("parts", "\n".join(lines))
        return 1
    n = 0
    for l in lines:
        if "fetch error" in l or "fetch failed" in l:
            record("parts", False, l[:300])
            report_error("parts", l[:600])
            continue
        if l.startswith("PARTWATCH") or "stopped (other watcher fired)" in l:
            continue  # "looked Nx at M parts ... nothing actionable", fetch errors, termination notice
        emit("parts", l[:600])
        n += 1
    return n


def parts_state_mtime():
    try:
        return (paths.LOG / "watchd_parts_state.json").stat().st_mtime
    except OSError:
        return None


def launch_parts():
    env = flags.environ({"PRINCIPIA_PARTS_STATE": str(paths.LOG / "watchd_parts_state.json"),
                         "PRINCIPIA_PARTS_CHANGES": str(paths.LOG / "watchd_parts_changes.log")})
    return subprocess.Popen(watchall.self_cmd("parts", "watch", "--every", "2", "--max", "30"),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)


def pid_alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def daemon_alive():
    try:
        return pid_alive(int(PIDFILE.read_text().strip()))
    except (OSError, ValueError):
        return False


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv

    def arg(name, default):
        return float(a[a.index(name) + 1]) if name in a else default

    chat_every, queue_every, once = arg("--chat-every", 60), arg("--queue-every", 300), "--once" in a
    if daemon_alive() and PIDFILE.read_text().strip() != str(os.getpid()):
        print(f"watchd already running (pid {PIDFILE.read_text().strip()})", file=sys.stderr)
        return 1
    paths.LOG.mkdir(exist_ok=True)
    PIDFILE.write_text(str(os.getpid()))
    watch.STATE = str(STATE)
    child = None
    stop = []
    signal.signal(signal.SIGTERM, lambda *_: stop.append(1))
    signal.signal(signal.SIGINT, lambda *_: stop.append(1))
    try:
        state = watch.load_state()
        t0 = time.time()
        for s_ in SOURCES:  # a restarted daemon starts every source fresh: old failures are not new news
            record(s_, True, now=t0)
        next_chat = next_q = next_res = 0.0
        while not stop:
            now = time.time()
            if now >= next_res:
                next_res = now + 60
                try:
                    check_stale(now)
                    check_resources(now)
                except Exception as e:
                    emit("error", f"watchd resource check failed: {e!r}", urgent=False)
            if now >= next_chat:
                next_chat = now + chat_every
                try:
                    poll_chat(state)
                    paths.write_json(watch.STATE, state)
                except Exception as e:  # a bad poll must never kill the daemon
                    report_error("chat", f"watchd chat poll failed: {e!r}")
                    for s_ in ("agent chat", "human chat", "holds"):
                        record(s_, False, repr(e))
            if now >= next_q:
                next_q = now + queue_every
                try:
                    errs = []
                    qs = watchall.queue_stuck(60, on_error=errs.append)
                    record("queue", not errs, errs[0] if errs else None)
                    if errs:
                        report_error("queue", f"[queue check failed: {errs[0]}]")
                    if qs:
                        emit("queue", qs, urgent=read_mode() != "sleep")
                except Exception as e:
                    record("queue", False, repr(e))
                    report_error("queue", f"[queue check failed: {e!r}]")
            try:
                if check_usage(state, now):
                    paths.write_json(watch.STATE, state)
            except Exception as e:
                report_error("usage", f"watchd usage check failed: {e!r}")
            parts_ok = parts_state_mtime()  # partwatch rewrites its state file after every good fetch
            if parts_ok:
                record("parts", True, now=parts_ok)
            if child is None and not once:
                child = launch_parts()
            if child is not None and child.poll() is not None:
                handle_parts_output(child.communicate(timeout=30)[0])
                child = launch_parts()
            if once:
                break
            time.sleep(5)
    finally:
        if child is not None and child.poll() is None:
            child.terminate()
            try:
                child.communicate(timeout=30)
            except Exception:
                pass
        try:
            if PIDFILE.read_text().strip() == str(os.getpid()):
                PIDFILE.unlink()
        except OSError:
            pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
