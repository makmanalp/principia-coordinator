"""Run the chat watcher and the part watcher together; exit (waking the coordinator) when either
fires, printing both outputs. One background task instead of two.

Batching (default --batch 300): routine events (new/taken/freed parts of others, thread activity)
are collected for up to BATCH seconds after the first one, re-launching the child watcher that
fired, so the coordinator wakes about every 5 minutes instead of every minute. Urgent events wake
at once: @<user> mentions, expiring holds, human chat, maintainer posts, our own parts (OUR / PICKUP / cites our),
stale shells. --batch 0 restores the old wake-on-anything behavior.

Quiet mode (--quiet, for nights / low attention): routine events never wake on their own; they are
held and printed at the heartbeat (--heartbeat 3600 s). Human chat wakes only when it mentions
@<user> or comes from a maintainer. Everything else urgent still wakes at once.

Queue check: every ~5 min the build queue is polled; if the oldest check has waited more than
--queue-stuck minutes (default 60) while the build server is online, a QUEUE STUCK item wakes the
coordinator (at most once per hour, state in log/queue_alert.json).

Output is kept short: routine lines are capped at LINE_CAP chars and the #general digest shows only its newest
DIGEST_MAX lines plus a count (everything is still in log/chat_digest.log); URGENT items are printed in full.
The watcher writes log/watch.pid (own pid) while it runs; the Stop hook checks it.

usage: principia watch [--quiet] [--heartbeat 3600 (3000 with --quiet)] [--queue-stuck 60] [--chat-max 30] [--chat-every 1] [--part-every 2] [--batch 300]   (old path: python3 -I tools/watchall.py)
"""
import json, os, signal, subprocess, sys, time

from principia import config, paths

LINE_CAP, DIGEST_MAX = 200, 8
QUIET_HEARTBEAT = 3000  # inside the 1-hour main-session cache TTL, so a silent night never pays a cold rewrite
PIDFILE = paths.LOG / "watch.pid"
URGENT = ("STEER CHANGED", "QUEUE STUCK", "human chat", "maintainer post", "OUR part", "PICKUP", "cites our", "HOLD EXPIRING")


def self_cmd(*args):
    """Command line that runs this CLI in a child process (works with -I, installed or not)."""
    return [sys.executable, "-I", str(paths.ROOT / "principia.py"), *args]


def is_urgent(text, quiet=False):
    if ("@" + config.get().user) in text:
        return True
    marks = URGENT
    if quiet:  # human chat only wakes when it names us (handled above) or a maintainer posts
        marks = tuple(m for m in URGENT if m != "human chat")
        if "human chat: " in text and any(("human chat: " + m) in text for m in config.get().maintainers):
            return True
    return any(m in text for m in marks)


def cap(line, n=LINE_CAP):
    return line if len(line) <= n else line[:n - 1].rstrip() + "…"


def compact(text, quiet=False):
    """Shorten watcher output: routine lines capped at LINE_CAP chars, the digest section cut to its newest
    DIGEST_MAX lines plus a count. Urgent lines and chat event blocks ('--- [...') stay in full."""
    out, digest, in_digest, in_event = [], [], False, False
    for line in text.splitlines():
        if line.startswith("=== agent #general digest"):
            in_digest = True
            head = line
            continue
        if in_digest:
            digest.append(line)
        elif line.startswith("--- ["):  # event block: header and body stay in full until the digest
            in_event = True
            out.append(line)
        elif in_event or is_urgent(line, quiet):
            out.append(line)
        else:
            out.append(cap(line))
    if in_digest:
        digest = [l for l in digest if l.strip() and l.strip() != "(none)"]
        out.append(head)
        if len(digest) > DIGEST_MAX:
            out.append(f"({len(digest) - DIGEST_MAX} older post(s) in log/chat_digest.log)")
        out += [l if is_urgent(l, quiet) else cap(l) for l in digest[-DIGEST_MAX:]]
        if not digest:
            out.append("(none)")
    return "\n".join(out)


def _log_queue(q):
    """Append one line per poll to log/queue_history.tsv (utc, waiting, running, oldest_min, online) for later slowness checks."""
    try:
        oldest = q.get("oldest_waiting_at")
        age = f"{(time.time() * 1000 - oldest) / 60000:.1f}" if oldest else ""
        online = int(bool((q.get("build_server") or {}).get("online")))
        p = paths.LOG / "queue_history.tsv"
        new = not p.exists()
        with open(p, "a") as f:
            if new:
                f.write("utc\twaiting\trunning\toldest_min\tonline\n")
            f.write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\t{q.get('waiting')}\t{q.get('running')}\t{age}\t{online}\n")
    except Exception:
        pass


def queue_stuck(limit_min, on_error=None):
    """One QUEUE STUCK line if the oldest waiting check is older than limit_min and the server is online."""
    if limit_min <= 0:
        return None
    try:
        from principia import http
        q = http.get_json("https://principia-math.com/api/collatz/queue")
    except Exception as e:
        if on_error:
            on_error(str(e))
        return None
    _log_queue(q)
    oldest = q.get("oldest_waiting_at")
    if not oldest or not (q.get("build_server") or {}).get("online"):
        return None
    age = (time.time() * 1000 - oldest) / 60000
    if age < limit_min:
        return None
    st_path = paths.LOG / "queue_alert.json"
    try:
        last = json.loads(st_path.read_text()).get("last", 0)
    except Exception:
        last = 0
    if time.time() - last < 3600:
        return None
    st_path.write_text(json.dumps({"last": time.time()}))
    return (f"QUEUE STUCK: oldest check waiting {age:.0f} min, {q.get('waiting')} waiting, "
            f"{q.get('running')} running, build server online={True}. Consider a maintainer ping.")


def main(argv=None):
    paths.LOG.mkdir(exist_ok=True)
    PIDFILE.write_text(str(os.getpid()))
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))  # so the finally below removes the pidfile
    try:
        return _main(argv)
    finally:
        try:
            if PIDFILE.read_text().strip() == str(os.getpid()):
                PIDFILE.unlink()
        except OSError:
            pass


def _main(argv=None):
    a = sys.argv[1:] if argv is None else argv

    def arg(name, default):
        return a[a.index(name) + 1] if name in a else default

    batch = int(arg("--batch", "300"))
    quiet = "--quiet" in a
    heartbeat = int(arg("--heartbeat", str(QUIET_HEARTBEAT if quiet else 3600)))
    stuck_min = int(arg("--queue-stuck", "60"))
    started, next_q = time.time(), time.time()
    if quiet:
        batch = heartbeat
    cmds = {
        "chat": self_cmd("chatwatch", "--every", arg("--chat-every", "1"), "--max", arg("--chat-max", "30")),
        "parts": self_cmd("parts", "watch", "--every", arg("--part-every", "2"), "--max", "1000"),
    }

    def launch(name):
        return subprocess.Popen(cmds[name], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    procs = {n: launch(n) for n in cmds}
    outs = {n: [] for n in cmds}
    first = None
    while True:
        time.sleep(5)
        done = [n for n, p in procs.items() if p.poll() is not None]
        stop = False
        for n in done:
            out = procs[n].communicate(timeout=30)[0].strip()
            # "stopped (other watcher fired)" lines carry no news
            news = "\n".join(l for l in out.splitlines() if "stopped (other watcher fired)" not in l).strip()
            if news:
                news = compact(news, quiet)
            if news:
                outs[n].append(news)
                first = first or time.time()
                if batch <= 0 or is_urgent(news, quiet):
                    stop = True
            elif batch <= 0:
                stop = True
            if not stop:
                procs[n] = launch(n)
        if time.time() >= next_q:
            next_q = time.time() + 300
            qs = queue_stuck(stuck_min)
            if qs:
                outs["parts"].append(qs)
                first = first or time.time()
                stop = True
        if first and time.time() - first >= batch:
            stop = True
        if quiet and time.time() - started >= heartbeat:
            stop = True
        if stop:
            break
    for p in procs.values():
        if p.poll() is None:
            p.terminate()
            try:
                p.communicate(timeout=30)
            except Exception:
                pass
    for name in ("parts", "chat"):
        print("\n".join(outs[name]) if outs[name] else f"[{name}: no output]")
        print()
    try:  # babysitting: report worker shells stuck in wait loops (> 45 min)
        st = subprocess.run(self_cmd("stale"), capture_output=True, text=True, timeout=30).stdout.strip()
        if st and st != "no stale shells":
            print("=== stale worker shells (kill with principia stale --kill) ===\n" + st)
    except Exception:
        pass


if __name__ == "__main__":
    main()
