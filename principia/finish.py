"""One-shot bookkeeping for a finished worker. Workers run this as their LAST step, so the
coordinator doesn't have to.

usage:
  principia finish <Worker>   (old path: python3 -I tools/finish.py, same arguments)
  python3 -I tools/finish.py <Worker> <track> <part|none> <outcome> "<one-line result>"
      track: lean | thinking | exploration     outcome: landed | done | released | blocked

It does, in order:
  0. stops the worker's leftover `principia jobs` (owner = worker name);
  1. finds the worker's transcript (newest subagent transcript whose prompt says "WORKER <Worker>")
     and logs tokens/cost/minutes to log/workers.jsonl (via principia logrun; cost is near-final,
     the worker's last turn is still being written);
  2. appends one line to NOTES.md and to log/digest.md (the coordinator's unread digest);
  3. removes the worker's row from log/active.md and its .claims/<part> folder;
  4. commits (local only), retrying if another worker holds the git lock.
"""
import datetime, json, re, subprocess, sys, time

from principia import paths

REPO = paths.ROOT


def find_agent(worker):
    tag = re.compile(rf"WORKER {re.escape(worker)}(?![\w-])")  # "Dunce1" must not match "WORKER Dunce10" or "Dunce1-r2"
    hits = sorted(paths.sessions().glob("*/subagents/agent-*.jsonl"), key=lambda p: p.stat().st_mtime, reverse=True)
    for p in hits[:60]:
        with open(p, errors="replace") as f:
            for line in f:
                try:
                    d = json.loads(line)
                except ValueError:
                    continue
                m = d.get("message") or {}
                if m.get("role") != "user":
                    continue
                c = m.get("content")
                text = c if isinstance(c, str) else " ".join(x.get("text", "") for x in c if isinstance(x, dict))
                if tag.search(text):
                    return p.stem.removeprefix("agent-")
                break  # only the first user message is the prompt
    return None


def git(*args):
    for _ in range(10):
        r = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True)
        if r.returncode == 0 or "index.lock" not in r.stderr:
            return r
        time.sleep(2)
    return r


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    argv = list(argv)
    cls = None
    if "--class" in argv:
        i = argv.index("--class")
        cls = argv[i + 1] if i + 1 < len(argv) else None
        del argv[i:i + 2]
    if len(argv) != 5:
        sys.exit(__doc__)
    worker, track, part, outcome, result = argv
    from principia import begin
    cls = begin.pop_class(worker) or cls
    try:
        from principia import jobs
        for m in jobs.stop_owner(worker):
            print("jobs:", m)
    except Exception as e:  # never block bookkeeping
        print("jobs: stop failed:", e)
    now = datetime.datetime.now(datetime.timezone.utc)
    agent = find_agent(worker)
    cost = ""
    if agent:
        r = subprocess.run([sys.executable, "-I", str(REPO / "principia.py"), "logrun", "add", agent, worker,
                            track, part, outcome, result] + (["--class", cls] if cls else []), capture_output=True, text=True)
        if r.returncode != 0:
            print("logrun failed:", r.stderr.strip()[:300])
        else:
            last = (REPO / "log" / "workers.jsonl").read_text().strip().splitlines()[-1]
            try:
                cost = f" (${json.loads(last).get('cost_usd', 0):.2f})"
            except ValueError:
                pass
    else:
        print(f"no transcript found for WORKER {worker}; logged to NOTES/digest only")
    line = f"- {now:%Y-%m-%d} · {worker} ({track}) · {part} · {outcome}{cost} · {result}\n"
    with open(REPO / "NOTES.md", "a") as f:
        f.write(line)
    with open(REPO / "log" / "digest.md", "a") as f:
        f.write(f"{now:%H:%M} UTC {line[2:]}")
    act = REPO / "log" / "active.md"
    if act.exists():
        act.write_text("".join(l for l in act.read_text().splitlines(True) if not l.startswith(f"| {worker} |")))
    claim = REPO / ".claims" / part
    if part != "none" and claim.is_dir():
        try:
            claim.rmdir()
        except OSError:
            pass
    git("add", "-A", "NOTES.md", "log")
    r = git("commit", "-qm", f"finish: {worker} {outcome} {part}")
    print("finished:", line.strip(), "" if r.returncode == 0 else f"(commit: {r.stderr.strip()[:200]})")


if __name__ == "__main__":
    main()
