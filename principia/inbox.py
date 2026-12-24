"""Read the event inbox written by `principia watchd` (log/inbox.jsonl), with a cursor (log/inbox.cursor).

  principia inbox                    print unread events, advance the cursor, exit
  principia inbox --peek             print unread events, leave the cursor
  principia inbox --wait [--timeout S]
        block until an unread URGENT event exists or S seconds pass (default 3000, i.e. a heartbeat inside the
        1-hour main-session cache TTL), then print and advance. Always exits 0: run it as the background wake task.

  principia inbox --wait --rewake [--timeout S]     (Stop-hook mode, see docs/WATCHER-V2.md)
        stdin hook JSON is ignored. Blocks until an unread urgent event, the mode's heartbeat (day 1800 s, night 3000 s,
        sleep: none) or S seconds, then prints the digest to STDERR and exits 2 (asyncRewake wakes the session).
        watchd dead: exits 2 at once. Nothing to report at the timeout: one-line heartbeat, exit 2; in sleep mode exit 0
        silently. Single waiter: log/inbox.waiter holds "pid start"; a newer waiter takes it over and the older one
        exits 0 silently, without printing or touching the cursor.

Output is compact: urgent events in full, routine ones only as counts per kind. The first line says whether
watchd is alive, so a dead daemon is never silent.
"""
import json, os, re, sys, time

from principia import config, paths, watchd

CURSOR = paths.LOG / "inbox.cursor"
HEARTBEAT = 3000
WAITER = paths.LOG / "inbox.waiter"
HEARTBEATS = {"day": 1800, "night": 3000}  # rewake mode; sleep has none (urgent only)
POLL = 2


def get_cursor():
    try:
        return int(CURSOR.read_text().strip())
    except (OSError, ValueError):
        return 0


def set_cursor(pos):
    tmp = CURSOR.with_name(CURSOR.name + ".tmp")
    tmp.write_text(str(pos))
    tmp.replace(CURSOR)


def read_unread():
    """-> (events, new_cursor). Only complete lines count; a cursor beyond the file (truncated log) restarts at 0."""
    try:
        data = watchd.INBOX.read_bytes()
    except OSError:
        return [], 0
    pos = get_cursor()
    if pos > len(data):
        pos = 0
    chunk = data[pos:]
    end = chunk.rfind(b"\n") + 1
    events = []
    for raw in chunk[:end].splitlines():
        try:
            events.append(json.loads(raw))
        except ValueError:
            pass
    return events, pos + end


def local_clock(now=None):
    """The user's local time, a bell tower for the coordinator: 'Sun 1:31 PM EST, afternoon'."""
    t = time.localtime(now)
    h = t.tm_hour
    part = "night" if h < 6 else "morning" if h < 12 else "afternoon" if h < 17 else "evening" if h < 22 else "night"
    return f"{time.strftime('%a', t)} {(h % 12) or 12}:{t.tm_min:02d} {'AM' if h < 12 else 'PM'} {time.strftime('%Z', t)}, {part}"


def render(events, heartbeat=False):
    urgent = [e for e in events if e.get("urgent")]
    routine = [e for e in events if not e.get("urgent")]
    lines = [f"inbox {time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())} ({local_clock()}): mode={watchd.read_mode()}, "
             f"watchd {'alive' if watchd.daemon_alive() else 'DEAD (start: ./p watchd, or launchd)'}"
             + (", heartbeat" if heartbeat and not urgent else "")]
    for e in urgent:
        lines.append(f"URGENT [{e.get('kind')} {time.strftime('%H:%M', time.gmtime(e.get('ts', 0)))}] {e.get('text', '')}")
    if routine:
        kinds = {}
        for e in routine:
            kinds[e.get("kind", "?")] = kinds.get(e.get("kind", "?"), 0) + 1
        lines.append(f"routine: {len(routine)} unread ({', '.join(f'{n} {k}' for k, n in sorted(kinds.items()))}); "
                     "details in log/inbox.jsonl, log/watchd_parts_changes.log, log/chat_digest.log")
        latest = [e for e in routine if e.get("kind") == "usage"]
        if latest:  # the usage heartbeat is the point of that ping: show the newest line, not just a count
            lines.append(latest[-1].get("text", ""))
        mine = f"human chat: {config.get().user} ·"
        for e in routine:  # the user's own human-chat posts: never wake, but show a one-line preview
            t = e.get("text", "")
            if mine in t:
                body = " ".join(t.split("\n")[1:]).strip()
                # a request to the coordinator can sit at the end of a long post: show those in full
                cap = 1500 if re.search(r"coordinator|human here", body, re.I) else 160
                lines.append(f"you (human chat {time.strftime('%H:%M', time.gmtime(e.get('ts', 0)))}): "
                             + (body[:cap] + ("…" if len(body) > cap else "")))
    for name, ok, err in watchd.stale_sources():  # not only unread events: shown on every look until it recovers
        lines.append(f"STALE: {name} no success since {time.strftime('%H:%M UTC', time.gmtime(ok))}"
                     + (f" (last error: {err})" if err else ""))
    if not events:
        lines.append("no unread events")
    return "\n".join(lines)


def claim_waiter():
    """Become the single rewake waiter; returns our token. The previous owner sees the change and exits."""
    token = f"{os.getpid()} {time.time():.6f}"
    tmp = WAITER.with_name(WAITER.name + f".{os.getpid()}.tmp")
    tmp.write_text(token)
    tmp.replace(WAITER)
    return token


def still_waiter(token):
    try:
        return WAITER.read_text().strip() == token
    except OSError:
        return False


def release_waiter(token):
    if still_waiter(token):
        try:
            WAITER.unlink()
        except OSError:
            pass


def rewake(a, stdin=None):
    """Hook mode. Returns the exit code: 2 = wake the session (message on stderr), 0 = silent."""
    try:  # the hook JSON is not needed; just drain it
        (sys.stdin if stdin is None else stdin).read()
    except Exception:
        pass
    timeout = float(a[a.index("--timeout") + 1]) if "--timeout" in a else HEARTBEAT
    if not watchd.daemon_alive():
        print("watchd is DOWN: run `./p watchd` with run_in_background", file=sys.stderr)
        return 2
    token = claim_waiter()
    start = time.time()
    try:
        while True:
            if not still_waiter(token):
                return 0  # superseded by a newer waiter: stay silent, leave the cursor alone
            mode = watchd.read_mode()
            if not watchd.daemon_alive():
                print("watchd is DOWN: run `./p watchd` with run_in_background", file=sys.stderr)
                return 2
            events, new = read_unread()
            urgent = any(e.get("urgent") for e in events)
            limit = min(timeout, HEARTBEATS.get(mode, timeout))
            expired = time.time() - start >= limit
            if urgent or expired:
                if expired and not urgent and mode == "sleep":
                    return 0
                if not still_waiter(token):
                    return 0
                text = render(events, heartbeat=expired and not urgent)
                if not urgent and not events:
                    text = text.replace("\nno unread events", "")
                set_cursor(new)
                print(text, file=sys.stderr)
                return 2
            time.sleep(POLL)
    finally:
        release_waiter(token)


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv
    if "--wait" in a and "--rewake" in a:
        if (paths.LOG / "no-watch").exists():  # watcher off on purpose (e.g. before /restart): stay silent
            try:
                sys.stdin.read()
            except Exception:
                pass
            return 0
        return rewake(a)
    timeout = float(a[a.index("--timeout") + 1]) if "--timeout" in a else HEARTBEAT
    start = time.time()
    while True:
        events, new = read_unread()
        urgent = any(e.get("urgent") for e in events)
        timed_out = time.time() - start >= timeout
        if "--wait" not in a or urgent or timed_out:
            print(render(events, heartbeat="--wait" in a and timed_out))
            if "--peek" not in a:
                set_cursor(new)
            return 0
        time.sleep(2)


if __name__ == "__main__":
    sys.exit(main())
