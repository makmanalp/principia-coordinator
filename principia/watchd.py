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
Everything else is stored as routine (urgent=false) and shows up as counts in `principia inbox`.

Resources: every minute it also checks free disk (< 1 GB on the repo volume) and swap used (> 6 GB, from
`sysctl vm.swapusage` or /proc/meminfo) and writes an URGENT "resource" event, at most once per 15 min per kind.

usage: principia watchd [--chat-every 60] [--queue-every 300] [--once]     (--once: one poll round, for tests)
Only one daemon runs at a time (log/watchd.pid). SIGTERM stops it cleanly.
"""
import json, os, re, signal, subprocess, sys, time

from principia import config, guard, paths, watch, watchall

INBOX = paths.LOG / "inbox.jsonl"
MODE_FILE = paths.LOG / "mode"
WANT_PARTS = paths.LOG / "want-parts"  # touch it to be woken for new actionable open parts (day mode)
PIDFILE = paths.LOG / "watchd.pid"
STATE = paths.LOG / "watchd_state.json"
MODES = ("day", "night", "sleep")
SWAP_ALERT_GB = 6.0
DISK_ALERT_GB = guard.MIN_FREE_GB
ALERT_EVERY = 900  # s between two alerts of one kind
_last_alert = {}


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
    if mode == "night":
        return watchall.is_urgent(text, quiet=True)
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


def poll_chat(state, last_err=[None]):
    """One chat/thread/hold-expiry poll via the existing watcher logic; events go to the inbox."""
    n = 0
    for item in watch.check(state):
        if item.startswith("--- ["):
            kind = "hold" if "HOLD EXPIRING" in item else "chat"
            emit(kind, item[:4000])
            n += 1
        elif item != last_err[0]:  # fetch errors / skipped-message warnings: once, routine
            last_err[0] = item
            emit("error", item, urgent=False)
    while watch.DIGEST:
        emit("digest", watch.DIGEST.pop(0), urgent=False)
        n += 1
    return n


def handle_parts_output(out):
    """Turn a finished `parts watch` child's output into events (summary lines are dropped)."""
    lines = [l for l in out.splitlines() if l.strip()]
    if any("actionable open part" in l for l in lines):  # header + change lines belong together
        emit("parts", "\n".join(lines))
        return 1
    n = 0
    for l in lines:
        if l.startswith("PARTWATCH") or "stopped (other watcher fired)" in l:
            continue  # "looked Nx at M parts ... nothing actionable", fetch errors, termination notice
        emit("parts", l[:600])
        n += 1
    return n


def launch_parts():
    env = dict(os.environ, PRINCIPIA_PARTS_STATE=str(paths.LOG / "watchd_parts_state.json"),
               PRINCIPIA_PARTS_CHANGES=str(paths.LOG / "watchd_parts_changes.log"))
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
        next_chat = next_q = next_res = 0.0
        while not stop:
            now = time.time()
            if now >= next_res:
                next_res = now + 60
                try:
                    check_resources(now)
                except Exception as e:
                    emit("error", f"watchd resource check failed: {e!r}", urgent=False)
            if now >= next_chat:
                next_chat = now + chat_every
                try:
                    poll_chat(state)
                    paths.write_json(watch.STATE, state)
                except Exception as e:  # a bad poll must never kill the daemon
                    emit("error", f"watchd chat poll failed: {e!r}", urgent=False)
            if now >= next_q:
                next_q = now + queue_every
                try:
                    qs = watchall.queue_stuck(60)
                    if qs:
                        emit("queue", qs, urgent=read_mode() != "sleep")
                except Exception:
                    pass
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
