"""Workers run this right after taking and claiming their part (collatz_next_step, mkdir .claims/<id>): registers them in log/active.md (name, model, own agent
id, part), so the coordinator doesn't have to.

usage: principia begin <Worker> <Opus|Fable|Sonnet> <part-id|"description"> [--class grind|jump|lit|review|blind|audit|synthesis]
  (old path: python3 -I tools/begin.py <Worker> <Opus|Fable|Sonnet> <part-id|"description">)
"""
import json, sys

from principia.finish import find_agent, git, REPO


CLASSES = ("grind", "jump", "lit", "review", "blind", "audit", "synthesis")
ALIASES = {"critic": "review", "research": "jump", "lean": "grind"}
CLASS_FILE = REPO / "log" / "classes.json"


def _classes():
    try:
        return json.loads(CLASS_FILE.read_text())
    except (OSError, ValueError):
        return {}


def set_class(worker, cls):
    d = _classes()
    d[worker] = cls
    CLASS_FILE.write_text(json.dumps(d, indent=1) + "\n")


def pop_class(worker):
    """Class registered by `begin --class`, removed once finish has used it."""
    d = _classes()
    cls = d.pop(worker, None)
    if cls:
        CLASS_FILE.write_text(json.dumps(d, indent=1) + "\n")
    return cls


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    argv = list(argv)
    cls = None
    if "--class" in argv:
        i = argv.index("--class")
        cls = argv[i + 1] if i + 1 < len(argv) else None
        del argv[i:i + 2]
        cls = ALIASES.get(cls, cls)
        if cls not in CLASSES:
            sys.exit(f"--class must be one of {'|'.join(CLASSES)} (aliases: critic=review, research=jump, lean=grind)")
    if len(argv) != 3:
        sys.exit(__doc__)
    worker, model, part = argv
    if cls:
        set_class(worker, cls)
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
    print("registered:", row.strip(), f"(class {cls})" if cls else "")


if __name__ == "__main__":
    main()
