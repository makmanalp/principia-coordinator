"""Claude Code Stop hook: refuse to end the coordinator's turn while no `./p watch` is running.

The watcher is the coordinator's only wake-up signal; it exits on every batch and must be re-armed.
Forgetting that once (11 Dec 22:09) left the session deaf for an hour. Wired in .claude/settings.json
as a Stop hook (subagents fire SubagentStop, so workers are unaffected).

  principia _stophook            hook mode: reads the hook JSON on stdin; exit 2 + reason = keep going
  principia _stophook --status   print whether a watcher is alive (exit 0 alive, 1 dead)

Opt out (watcher off on purpose, or another session in this folder): `touch log/no-watch`.
"""
import json
import os
import subprocess
import sys
import time

from principia import paths

OPT_OUT = paths.LOG / "no-watch"


PIDFILE = paths.LOG / "watch.pid"  # written by `principia watch`, removed on exit


def pid_alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def watcher_alive():
    """Pidfile first (exact, cheap); pgrep only when there is no pidfile (older watcher, or never started)."""
    try:
        return pid_alive(int(PIDFILE.read_text().strip()))
    except (OSError, ValueError):
        pass
    r = subprocess.run(["pgrep", "-f", "principia.py watch"], capture_output=True, text=True)
    return r.returncode == 0 and r.stdout.strip() != ""


V2_FLAG = paths.LOG / "watcher-v2"  # exists = watcher v2 mode: liveness means watchd, not `./p watch`


def watchd_alive():
    from principia import watchd
    return watchd.daemon_alive()


def stale_note(check):
    """'; stale: parts since 12:00 UTC, ...' for sources with no successful poll lately (watchd health file)."""
    if not check:
        return ""
    from principia import watchd
    st = watchd.stale_sources()
    return "; stale: " + ", ".join(f"{n} since {time.strftime('%H:%M UTC', time.gmtime(ok))}" for n, ok, _ in st) if st else ""


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    v2 = V2_FLAG.exists()
    if "--status" in argv:
        alive = watchd_alive() if v2 else watcher_alive()
        print(("watchd: " if v2 else "watcher: ") + ("alive" if alive else "DEAD") + stale_note(v2 and alive))
        return 0 if alive else 1
    try:
        data = json.loads(sys.stdin.read() or "{}")
    except ValueError:
        data = {}
    if data.get("stop_hook_active"):  # already blocked once this stop: don't loop
        return 0
    if v2:
        if OPT_OUT.exists():
            return 0
        if watchd_alive():
            # A stale source is reported once, as an urgent inbox event (watchd), not here: blocking every stop
            # during a long platform outage would cost a turn per stop. `--status` still shows it.
            return 0
        print("watchd is not running, so nothing will wake you. Start `./p watchd` with the Bash tool's "
              "run_in_background before ending the turn, or `touch log/no-watch` if it is off on purpose.",
              file=sys.stderr)
        return 2
    if OPT_OUT.exists() or watcher_alive():
        return 0
    print("No `./p watch` is running, so nothing will wake you. Restart it with the Bash tool's "
          "run_in_background (`./p watch`) before ending the turn, or `touch log/no-watch` if it is off "
          "on purpose.", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
