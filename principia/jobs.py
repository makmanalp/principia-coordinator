"""Scoped job manager: start long computations detached, stop only what we started and recorded.

usage:
  principia jobs run <name> [--owner W] [--cwd DIR] [--min-free-gb 2] [--mem-gb 3] -- <cmd...>
                                                                  start detached; log/jobs/<name>.log + .json;
                                                                  refuses to start below 1 GB free disk; memory cap
                                                                  --mem-gb (0 = none): RLIMIT_AS on Linux, RSS poll on macOS
  principia jobs list [--owner W] [--all]                         running jobs (--all: finished too)
  principia jobs stop <name> [--grace S]                          SIGTERM the recorded process group, then SIGKILL
  principia jobs stop --owner W [--grace S]                       stop all of W's live jobs
  principia jobs tail <name> [-n N]                               last log lines
  principia jobs gc                                               drop records+logs of jobs exited > 7 days ago

Safety: a job is signalled only if its record exists, its pid is alive and the OS start time of that pid
matches the recorded one (guards against pid reuse). Never matches by pattern. `principia finish` runs
`stop --owner <worker>` for you.
"""
import pathlib
import argparse
import json
import os
import signal
import subprocess
import sys
import time

from principia import flags, guard, paths


def jobs_dir():
    d = paths.LOG / "jobs"
    d.mkdir(parents=True, exist_ok=True)
    return d


def _ps(field, pid):
    r = subprocess.run(["ps", "-o", field + "=", "-p", str(pid)], capture_output=True, text=True,
                       env={**os.environ, "LC_ALL": "C"})
    return r.stdout.strip() if r.returncode == 0 else ""


def os_start(pid):
    """Process start time as the OS reports it ('' if no such process)."""
    return " ".join(_ps("lstart", pid).split())


def alive(pid):
    """True if pid exists and is not a zombie."""
    st = _ps("stat", pid)
    return bool(st) and not st.startswith("Z")


def load(name):
    p = jobs_dir() / f"{name}.json"
    return json.loads(p.read_text()) if p.exists() else None


def records():
    out = []
    for p in sorted(jobs_dir().glob("*.json")):
        try:
            out.append(json.loads(p.read_text()))
        except ValueError:
            pass
    return out


def is_live(rec):
    """Alive AND same process we started (start time matches)."""
    return alive(rec["pid"]) and os_start(rec["pid"]) == rec["start"]


# Tiny parent that records the command's exit status in <name>.exit (for `principia wait --job`). It ignores
# SIGTERM itself (a Python handler, reset to default at exec, so the command still gets it) and exits once the
# command does, so `stop` still sees the recorded pid alive until the whole group is gone.
WRAP = r"""
import os,signal,subprocess,sys,time
signal.signal(signal.SIGTERM,lambda *a:None)
cap=float(os.environ.get('PRINCIPIA_JOB_MEM_MB') or 0)
poll=os.environ.get('PRINCIPIA_JOB_MEM_POLL')=='1'
def rss():
    try: out=subprocess.run(['ps','-ax','-o','pgid=,rss='],capture_output=True,text=True).stdout
    except OSError: return 0.0
    me=str(os.getpgrp()); t=0
    for l in out.splitlines():
        f=l.split()
        if len(f)==2 and f[0]==me: t+=int(f[1])
    return t/1024
hit=None
try:
    p=subprocess.Popen(sys.argv[2:])
    while True:
        try: r=p.wait(timeout=2); break
        except subprocess.TimeoutExpired:
            if poll and cap:
                m=rss()
                if m>cap:
                    hit=m; os.killpg(os.getpgrp(),signal.SIGTERM)
                    try: r=p.wait(timeout=5)
                    except subprocess.TimeoutExpired: p.kill(); r=p.wait()
                    break
except OSError as e:
    print(e,flush=True); r=127
if cap and r!=0:
    lg=os.environ.get('PRINCIPIA_JOB_LOG')
    try: tail=open(lg,errors='replace').read()[-6000:] if lg else ''
    except OSError: tail=''
    if hit or any(k in tail for k in ('MemoryError','Cannot allocate memory','bad_alloc','out of memory')):
        print('JOB MEMORY CAP: killed at the %d MB cap%s; rerun with a larger --mem-gb (0 = no cap) or smaller chunks'%(cap,' (RSS %d MB)'%hit if hit else ''),flush=True)
open(sys.argv[1],'w').write(str(r)); sys.exit(r if r>=0 else 128-r)
"""


def exit_status(name):
    """The job's recorded exit status (negative: killed by that signal), or None if unknown/still running."""
    try:
        return int((jobs_dir() / f"{name}.exit").read_text().strip())
    except (OSError, ValueError):
        return None


def run(name, cmd, owner="", cwd=None, min_gb=guard.MIN_FREE_GB, mem_gb=guard.MAX_MEM_MB / 1000):
    if not name or "/" in name or name.startswith("."):
        raise SystemExit(f"bad job name: {name!r}")
    try:  # the data volume (job cwd) and the log volume must both have room
        guard.check_disk(str(cwd or os.getcwd()), min_gb, what=f"jobs run {name}: refusing to start")
        guard.check_disk(str(paths.LOG), min_gb, what=f"jobs run {name}: refusing to start")
    except guard.DiskLow as e:
        raise SystemExit(str(e))
    old = load(name)
    if old and is_live(old):
        raise SystemExit(f"job {name!r} is already running (pid {old['pid']}); stop it first")
    cwd = str(cwd or os.getcwd())
    log = jobs_dir() / f"{name}.log"
    ex = jobs_dir() / f"{name}.exit"
    ex.unlink(missing_ok=True)
    mb = guard.mem_mb_from_gb(mem_gb)
    env = flags.environ({"PRINCIPIA_JOB_MEM_MB": str(mb), "PRINCIPIA_JOB_LOG": str(log),
                         "PRINCIPIA_JOB_MEM_POLL": "" if guard.cap_kind() else "1"})
    pre = None
    if mb and guard.cap_kind():  # Linux: the kernel enforces RLIMIT_AS on the command; macOS: the wrapper polls RSS
        def pre():
            guard.limit_memory(mb)
    with open(log, "wb") as lf:
        proc = subprocess.Popen([sys.executable, "-I", "-c", WRAP, str(ex), *cmd], cwd=cwd, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT,
                                start_new_session=True, env=env, preexec_fn=pre)
    start = os_start(proc.pid)
    pid = proc.pid
    proc.returncode = 0  # detached on purpose: we never wait, so keep Popen.__del__ from warning "still running"
    rec = {"name": name, "pid": pid, "pgid": os.getpgid(pid) if alive(pid) else pid,
           "start": start, "owner": owner, "cmd": cmd, "cwd": cwd,
           "started_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "started_ts": time.time(), "log": str(log)}
    paths.write_json(jobs_dir() / f"{name}.json", rec)
    return rec


def stop(rec, grace=5.0):
    """Returns (ok, message). Signals only the recorded group of a verified live process."""
    name = rec["name"]
    if not alive(rec["pid"]):
        return False, f"{name}: refused, pid {rec['pid']} is not alive (already exited)"
    if os_start(rec["pid"]) != rec["start"]:
        return False, f"{name}: refused, pid {rec['pid']} start time differs from the record (pid reused?)"
    pgid = rec["pgid"]
    try:
        if os.getpgid(rec["pid"]) != pgid:
            return False, f"{name}: refused, pid {rec['pid']} is no longer in recorded group {pgid}"
    except ProcessLookupError:
        return True, f"{name}: already gone"
    try:
        os.killpg(pgid, signal.SIGTERM)
    except ProcessLookupError:
        return True, f"{name}: already gone"
    except PermissionError:
        return False, f"{name}: refused, no permission to signal group {pgid}"
    deadline = time.time() + grace
    while time.time() < deadline and alive(rec["pid"]):
        time.sleep(0.1)
    if alive(rec["pid"]):
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        time.sleep(0.2)
        return True, f"{name}: killed (SIGKILL after {grace:g}s), pid {rec['pid']}"
    return True, f"{name}: stopped (SIGTERM), pid {rec['pid']}"


def stop_owner(owner, grace=5.0):
    msgs = []
    for rec in records():
        if rec.get("owner") == owner and is_live(rec):
            msgs.append(stop(rec, grace)[1])
    return msgs


def _elapsed(sec):
    sec = int(sec)
    return f"{sec // 3600}h{sec % 3600 // 60:02d}m" if sec >= 3600 else f"{sec // 60}m{sec % 60:02d}s"


def last_line(path, width=120):
    try:
        with open(path, "rb") as f:
            f.seek(0, 2)
            f.seek(max(0, f.tell() - 4096))
            lines = f.read().decode(errors="replace").strip().splitlines()
        return lines[-1][:width] if lines else ""
    except OSError:
        return ""


def cmd_list(owner, show_all):
    n = 0
    for rec in records():
        if owner and rec.get("owner") != owner:
            continue
        live = is_live(rec)
        if not live and not show_all:
            continue
        n += 1
        cpu = _ps("%cpu", rec["pid"]) if live else "-"
        print(f"{rec['name']}  owner={rec.get('owner') or '-'}  {'running' if live else 'exited'}  "
              f"{_elapsed(time.time() - rec['started_ts'])}  cpu={cpu}  pid={rec['pid']}  | "
              f"{last_line(rec['log'])}")
    if not n:
        print("no jobs")


def cmd_gc(days=7):
    cut = time.time() - days * 86400
    n = 0
    for rec in records():
        p = jobs_dir() / f"{rec['name']}.json"
        if not is_live(rec) and p.stat().st_mtime < cut:
            for f in (p, jobs_dir() / f"{rec['name']}.log", jobs_dir() / f"{rec['name']}.exit"):
                f.unlink(missing_ok=True)
            n += 1
    print(f"gc: removed {n} job(s)")


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    sub, rest = argv[0], argv[1:]
    if sub == "run":
        if "--" not in rest:
            raise SystemExit("usage: jobs run <name> [--owner W] [--cwd DIR] [--min-free-gb G] [--mem-gb N] -- <cmd...>")
        i = rest.index("--")
        ap = argparse.ArgumentParser(prog="jobs run")
        ap.add_argument("name")
        ap.add_argument("--owner", default="")
        ap.add_argument("--cwd")
        ap.add_argument("--min-free-gb", type=float, default=guard.MIN_FREE_GB)
        ap.add_argument("--mem-gb", type=float, default=guard.MAX_MEM_MB / 1000,
                        help="memory cap for the command (RLIMIT_AS on Linux, RSS poll on macOS); 0 = none (default %(default)s)")
        a = ap.parse_args(rest[:i])
        cmd = rest[i + 1:]
        if not cmd:
            raise SystemExit("jobs run: no command after --")
        rec = run(a.name, cmd, a.owner, a.cwd, a.min_free_gb, a.mem_gb)
        print(f"{rec['name']} pid={rec['pid']} log={rec['log']}")
        return 0
    ap = argparse.ArgumentParser(prog="jobs " + sub)
    if sub == "list":
        ap.add_argument("--owner")
        ap.add_argument("--all", action="store_true")
        a = ap.parse_args(rest)
        cmd_list(a.owner, a.all)
    elif sub == "stop":
        ap.add_argument("name", nargs="?")
        ap.add_argument("--owner")
        ap.add_argument("--grace", type=float, default=5.0)
        a = ap.parse_args(rest)
        if bool(a.name) == bool(a.owner):
            raise SystemExit("usage: jobs stop <name> | jobs stop --owner W")
        if a.owner:
            msgs = stop_owner(a.owner, a.grace)
            print("\n".join(msgs) if msgs else f"no live jobs for {a.owner}")
        else:
            rec = load(a.name)
            if not rec:
                print(f"{a.name}: refused, no record")
                return 1
            ok, msg = stop(rec, a.grace)
            print(msg)
            return 0 if ok else 1
    elif sub == "tail":
        ap.add_argument("name")
        ap.add_argument("-n", type=int, default=20)
        a = ap.parse_args(rest)
        rec = load(a.name)
        if not rec:
            print(f"{a.name}: no record")
            return 1
        try:
            print("\n".join(pathlib.Path(rec["log"]).read_text(errors="replace").splitlines()[-a.n:]))
        except OSError as e:
            print(e)
            return 1
    elif sub == "gc":
        cmd_gc()
    else:
        raise SystemExit(f"unknown jobs command {sub!r}\n" + __doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
