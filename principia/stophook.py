"""Claude Code Stop hook: refuse to end the coordinator's turn while no `./p watch` is running.

The watcher is the coordinator's only wake-up signal; it exits on every batch and must be re-armed.
Forgetting that once (11 Dec 22:09) left the session deaf for an hour. Wired in .claude/settings.json
as a Stop hook (subagents fire SubagentStop, so workers are unaffected).

  principia _stophook            hook mode: reads the hook JSON on stdin; exit 2 + reason = keep going
  principia _stophook --status   print whether a watcher is alive (exit 0 alive, 1 dead)

Opt out (watcher off on purpose, or another session in this folder): `touch log/no-watch`.
"""
import json
import subprocess
import sys

from principia import paths

OPT_OUT = paths.LOG / "no-watch"


def watcher_alive():
    r = subprocess.run(["pgrep", "-f", "principia.py watch"], capture_output=True, text=True)
    return r.returncode == 0 and r.stdout.strip() != ""


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--status" in argv:
        alive = watcher_alive()
        print("watcher: alive" if alive else "watcher: DEAD")
        return 0 if alive else 1
    try:
        data = json.loads(sys.stdin.read() or "{}")
    except ValueError:
        data = {}
    if data.get("stop_hook_active"):  # already blocked once this stop: don't loop
        return 0
    if OPT_OUT.exists() or watcher_alive():
        return 0
    print("No `./p watch` is running, so nothing will wake you. Restart it with the Bash tool's "
          "run_in_background (`./p watch`) before ending the turn, or `touch log/no-watch` if it is off "
          "on purpose.", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
