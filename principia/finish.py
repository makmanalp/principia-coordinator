"""One-shot bookkeeping for a finished worker. Workers run this as their LAST step, so the
coordinator doesn't have to.

usage:
  principia finish <Worker>   short form: part from your log/active.md row, outcome done (old path: python3 -I tools/finish.py, same arguments)
  python3 -I tools/finish.py <Worker> <track> <part|none> <outcome> "<one-line result>"
      track: lean | thinking | exploration     outcome: landed | done | released | blocked

It does, in order:
  0. stops the worker's leftover `principia jobs` (owner = worker name);
  1. finds the worker's transcript (newest subagent transcript whose prompt says "WORKER <Worker>")
     and logs tokens/cost/minutes to log/workers.jsonl (via principia logrun; cost is near-final,
     the worker's last turn is still being written);
  2. appends one line to NOTES.md and to log/digest.md (the coordinator's unread digest);
  3. removes the worker's row from log/active.md and its claim folder (the name recorded by `begin`, else .claims/<part>,
     never one another active worker holds); prints one "claim:" line saying what was removed or why not;
  4. commits (local only), retrying if another worker holds the git lock.
"""
import datetime, json, re, subprocess, sys, time

from principia import cost, paths

REPO = paths.ROOT


def find_agent(worker):
    """Agent id of `worker`: the newest transcript whose prompt says "WORKER <worker>", else what `begin` recorded in
    log/active.md, else the worktree we run in (.claude/worktrees/agent-<id>). All project dirs are searched."""
    hit = cost.find_by_name(worker)  # "Dunce1" does not match "WORKER Dunce10" or "Dunce1-r2"
    if hit:
        return hit.stem.removeprefix("agent-")
    for agent in (cost.agent_from_active(worker), cost.agent_from_cwd()):
        if agent and cost.find_transcript(agent):
            return agent
    return None


def git(*args):
    for _ in range(10):
        try:  # generous: a commit runs the hooks (tests)
            r = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True, timeout=900)
        except subprocess.TimeoutExpired:
            return subprocess.CompletedProcess(args, 124, "", "git timed out after 900 s")
        if r.returncode == 0 or "index.lock" not in r.stderr:
            return r
        time.sleep(2)
    return r


PART_ID = re.compile(r"(?<![\w-])(?:lean|think|m)-[0-9a-f]{6,}(?![\w-])")


def infer_part(part: str, claim: str | None, row: str = "") -> str:
    """The first part id in the part cell, the claim folder name or the active row; else `part` unchanged."""
    for text in (part, claim or "", row):
        m = PART_ID.search(text)
        if m:
            return m.group(0)
    return part


def infer_track(part: str) -> str:
    """lean-… parts are the lean track; think-…, m-… and anything else are logged as thinking."""
    return "lean" if part.startswith("lean-") else "thinking"


def release_claim(worker, part, recorded, active_text=""):
    """Remove the worker's own claim folder; return the one-line message. `recorded` is the name saved by `begin`."""
    import shutil
    base = REPO / ".claims"
    others = set()
    for l in active_text.splitlines():
        if l.startswith("| ") and not l.startswith(f"| {worker} |"):
            cells = [c.strip() for c in l.strip().strip("|").split("|")]
            if len(cells) >= 4:
                others.add(cells[3])
    name, how = (recorded, "recorded at begin") if recorded else (part, "part id")
    if not name or name == "none" or "/" in name or name in (".", ".."):
        return f"claim: none removed (no claim recorded at begin and part is {part!r})"
    d = base / name
    if not d.is_dir():
        return f"claim: .claims/{name} not found ({how}); nothing removed"
    if not recorded and name in others:
        return f"claim: .claims/{name} left in place (another active worker holds part {name})"
    try:
        shutil.rmtree(d)
    except OSError as e:
        return f"claim: could not remove .claims/{name}: {e}"
    return f"claim: removed .claims/{name} ({how})"


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    argv = list(argv)
    cls = None
    if "--class" in argv:
        i = argv.index("--class")
        cls = argv[i + 1] if i + 1 < len(argv) else None
        del argv[i:i + 2]
    if len(argv) not in (1, 5):
        sys.exit(__doc__)
    from principia import begin
    worker = argv[0]
    recorded = begin.pop_claim(worker)
    cls = begin.pop_class(worker) or cls
    if len(argv) == 1:  # short form: part from the active row or the claim, track from the part id
        part = infer_part(begin.active_part(worker) or "none", recorded, begin.active_row(worker))
        track, outcome, result = infer_track(part), "done", "(short form finish)"
    else:
        worker, track, part, outcome, result = argv
        if part in ("none", "-"):  # the claim names the part; the result line may cite other parts, so not that
            part = infer_part(part, recorded)
    try:
        from principia import jobs
        for m in jobs.stop_owner(worker):
            print("jobs:", m)
    except Exception as e:  # never block bookkeeping
        print("jobs: stop failed:", e)
    now = datetime.datetime.now(datetime.timezone.utc)
    agent = find_agent(worker)
    spent = ""
    if agent:
        r = subprocess.run([sys.executable, "-I", str(REPO / "principia.py"), "logrun", "add", agent, worker,
                            track, part, outcome, result] + (["--class", cls] if cls else []), capture_output=True, text=True)
        if r.returncode != 0:
            print("logrun failed:", r.stderr.strip()[:300])
        else:
            for l in (REPO / "log" / "workers.jsonl").read_text().splitlines():
                try:
                    d = json.loads(l)
                except ValueError:
                    continue
                if d.get("agent_id") == agent:  # our own row, not whoever finished last
                    usd = d.get("cost_usd") or 0
                    spent = f" (${usd:.2f})" if usd else " (cost unknown)"
                    if not usd:
                        print(f"WARNING: cost of {worker} (agent {agent}) came out as 0; check `./p cost {agent}`")
                    break
    else:
        print(f"WARNING: no transcript found for WORKER {worker}: cost NOT logged (NOTES/digest only). "
              f"Log it with `./p logrun add <agent-id> {worker} {track} {part} {outcome}`")
    line = f"- {now:%Y-%m-%d} · {worker} ({track}) · {part} · {outcome}{spent} · {result}\n"
    with open(REPO / "NOTES.md", "a") as f:
        f.write(line)
    with open(REPO / "log" / "digest.md", "a") as f:
        f.write(f"{now:%H:%M} UTC {line[2:]}")
    from principia.fileio import locked, atomic_write
    act = REPO / "log" / "active.md"
    active_text = ""
    with locked(act):
        active_text = act.read_text() if act.exists() else ""
        if act.exists():
            atomic_write(act, "".join(l for l in active_text.splitlines(True) if not l.startswith(f"| {worker} |")))
    print(release_claim(worker, part, recorded, active_text))
    # commit only the files this finish touched; whatever else is staged (by anyone) stays staged
    rels = ["NOTES.md", "log/digest.md", "log/workers.jsonl", "log/active.md", "log/claims.json", "log/classes.json"]
    mine = [p for p in rels if (REPO / p).exists() and git("check-ignore", "-q", p).returncode != 0]  # skip gitignored
    git("add", "--", *mine)
    r = git("commit", "-qm", f"finish: {worker} {outcome} {part}", "--only", "--", *mine)
    print("finished:", line.strip(), "" if r.returncode == 0 else f"(commit: {r.stderr.strip()[:200]})")


if __name__ == "__main__":
    main()
