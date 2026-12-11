#!/usr/bin/env python3
"""List stuck background shells left by workers: wait loops (until/while + sleep), stray waitland
or watcher copies, running longer than --min minutes (default 45). With --kill, kill them.

usage: principia stale [--min 45] [--kill]   (old path: python3 -I tools/stale.py)

Common cause: `until ! pgrep -f "waitland.py --check X"` matches its own shell's command line, so it
never exits. Workers should run waitland directly instead (see WORKER.md).
"""
import os, re, signal, subprocess, sys


def etime_min(s):
    d, _, rest = s.partition("-") if "-" in s else ("0", "", s)
    parts = [int(x) for x in rest.split(":")]
    while len(parts) < 3:
        parts.insert(0, 0)
    h, m, sec = parts
    return int(d) * 1440 + h * 60 + m + sec / 60


WAITERS = re.compile(r"waitland\.py|principia(?:\.py)? wait\b")
WATCHERS = re.compile(r"tools/(watch|partwatch)\.py|principia(?:\.py)? (?:chatwatch|parts watch)\b")


def is_stuck(cmd, ppid, cwd=""):
    """Is this process a stuck waiter: a shell wait loop, a waitland/`principia wait`, an orphaned watcher
    (parent gone, ppid 1) or a scratch poll script?"""
    return bool((("until " in cmd or "while " in cmd) and "sleep" in cmd and "principia-collatz" in cmd + cwd)
                or WAITERS.search(cmd) or (WATCHERS.search(cmd) and ppid == 1)
                or re.search(r"scratchpad/\S*poll\S*\.py|/poll\.py", cmd))


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    mn = float(argv[argv.index("--min") + 1]) if "--min" in argv else 45
    out = subprocess.run(["ps", "-eo", "pid=,ppid=,etime=,command="], capture_output=True, text=True).stdout
    me = os.getpid()
    lines = []
    for ln in out.splitlines():
        m = re.match(r"\s*(\d+)\s+(\d+)\s+(\S+)\s+(.*)", ln)
        if not m:
            continue
        pid, ppid, et, cmd = int(m[1]), int(m[2]), m[3], m[4]
        if pid == me or "stale.py" in cmd or re.search(r"principia(?:\.py)? stale\b", cmd):
            continue
        if is_stuck(cmd, ppid, os.getcwd()) and etime_min(et) >= mn:
            lines.append((pid, et, cmd))
    for pid, et, cmd in lines:
        print(f"STALE pid {pid} up {et}: {' '.join(cmd.split())[-150:]}")
        if "--kill" in argv:
            try:
                os.kill(pid, signal.SIGTERM)
            except Exception as e:
                print(f"  kill failed: {e}")
    if not lines:
        print("no stale shells")


if __name__ == "__main__":
    main()
