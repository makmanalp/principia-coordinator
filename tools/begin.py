"""Workers run this as their FIRST step: registers them in log/active.md (name, model, own agent
id, part), so the coordinator doesn't have to.

usage: python3 -I tools/begin.py <Worker> <Opus|Fable|Sonnet> <part-id|"description">
"""
import pathlib, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from finish import find_agent, git, REPO  # noqa: E402


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    worker, model, part = sys.argv[1:]
    agent = find_agent(worker) or "?"
    act = REPO / "log" / "active.md"
    s = act.read_text() if act.exists() else "| Worker | Model | Agent ID | Part |\n|---|---|---|---|\n"
    lines = [l for l in s.splitlines(True) if not l.startswith(f"| {worker} |")]
    s = "".join(lines)
    row = f"| {worker} | {model} | {agent} | {part} |\n"
    s = s.replace("|---|---|---|---|\n", "|---|---|---|---|\n" + row, 1)
    act.write_text(s)
    git("add", str(act))
    git("commit", "-qm", f"begin: {worker} {part}\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>")
    print("registered:", row.strip())


if __name__ == "__main__":
    main()
