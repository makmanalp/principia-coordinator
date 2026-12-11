"""Workers run this right after taking and claiming their part (collatz_next_step, mkdir .claims/<id>): registers them in log/active.md (name, model, own agent
id, part), so the coordinator doesn't have to.

usage: principia begin <Worker> <Opus|Fable|Sonnet> <part-id|"description">
  (old path: python3 -I tools/begin.py <Worker> <Opus|Fable|Sonnet> <part-id|"description">)
"""
import sys

from principia.finish import find_agent, git, REPO


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if len(argv) != 3:
        sys.exit(__doc__)
    worker, model, part = argv
    agent = find_agent(worker) or "?"
    act = REPO / "log" / "active.md"
    s = act.read_text() if act.exists() else "| Worker | Model | Agent ID | Part |\n|---|---|---|---|\n"
    lines = [l for l in s.splitlines(True) if not l.startswith(f"| {worker} |")]
    s = "".join(lines)
    row = f"| {worker} | {model} | {agent} | {part} |\n"
    s = s.replace("|---|---|---|---|\n", "|---|---|---|---|\n" + row, 1)
    act.write_text(s)
    git("add", str(act))
    git("commit", "-qm", f"begin: {worker} {part}")
    print("registered:", row.strip())


if __name__ == "__main__":
    main()
