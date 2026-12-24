"""Workers run this right after taking and claiming their part (collatz_next_step, mkdir .claims/<id>): registers them in log/active.md (name, model, own agent
id, part), so the coordinator doesn't have to.

usage: principia begin <Worker> <Opus|Fable|Sonnet> <part-id|"description"> [--class grind|jump|lit|review|blind|audit|synthesis]
  (old path: python3 -I tools/begin.py <Worker> <Opus|Fable|Sonnet> <part-id|"description">)
  --class aliases: critic=review, research=jump (the recorded class is printed), lean=grind
  --claim NAME     the .claims/<NAME> folder you made when it differs from the part id (default: .claims/<part-id> if it exists);
                   `finish` removes exactly this folder
  --force-repeat   silence the repeat-part warning (printed, never blocking, when log/workers.jsonl shows this
                   part finished or released by a worker in the last 24 h: ask `collatz_next_step` with fresh:true)
"""
import datetime, json, sys

from principia.finish import find_agent, git, REPO
from principia.fileio import locked, atomic_write


CLASSES = ("grind", "jump", "lit", "review", "blind", "audit", "synthesis")
ALIASES = {"critic": "review", "research": "jump", "lean": "grind"}
CLASS_FILE = REPO / "log" / "classes.json"


def _classes():
    try:
        return json.loads(CLASS_FILE.read_text())
    except (OSError, ValueError):
        return {}


def set_class(worker, cls):
    with locked(CLASS_FILE):
        d = _classes()
        d[worker] = cls
        atomic_write(CLASS_FILE, json.dumps(d, indent=1) + "\n")


def pop_class(worker):
    """Class registered by `begin --class`, removed once finish has used it."""
    with locked(CLASS_FILE):
        d = _classes()
        cls = d.pop(worker, None)
        if cls:
            atomic_write(CLASS_FILE, json.dumps(d, indent=1) + "\n")
    return cls


CLAIM_FILE = REPO / "log" / "claims.json"


def _claims():
    try:
        return json.loads(CLAIM_FILE.read_text())
    except (OSError, ValueError):
        return {}


def set_claim(worker, name):
    with locked(CLAIM_FILE):
        d = _claims()
        d[worker] = name
        atomic_write(CLAIM_FILE, json.dumps(d, indent=1) + "\n")


def pop_claim(worker):
    """Claim folder name registered by `begin`, removed once finish has used it."""
    with locked(CLAIM_FILE):
        d = _claims()
        name = d.pop(worker, None)
        if name:
            atomic_write(CLAIM_FILE, json.dumps(d, indent=1) + "\n")
    return name


def active_part(worker):
    """Part cell of the worker's row in log/active.md, or None."""
    act = REPO / "log" / "active.md"
    if act.exists():
        for l in act.read_text().splitlines():
            if l.startswith(f"| {worker} |"):
                cells = [c.strip() for c in l.strip().strip("|").split("|")]
                if len(cells) >= 4:
                    return cells[3]
    return None


def active_row(worker: str) -> str:
    """The worker's whole row in log/active.md, or ''."""
    act = REPO / "log" / "active.md"
    if act.exists():
        for line in act.read_text().splitlines():
            if line.startswith(f"| {worker} |"):
                return line
    return ""


def recent_repeat(part, rows, now=None, hours=24):
    """Rows of workers.jsonl for the same part id that ended within `hours` (newest last)."""
    if not part or part.lower() in ("none", "-") or " " in part:
        return []
    now = now or datetime.datetime.now(datetime.timezone.utc)
    out = []
    for r in rows:
        if r.get("part") != part:
            continue
        try:
            end = datetime.datetime.fromisoformat(str(r.get("end", "")).replace("Z", "+00:00"))
        except ValueError:
            continue
        if now - end <= datetime.timedelta(hours=hours):
            out.append(r)
    return out


def repeat_warning(part, rows, now=None):
    hits = recent_repeat(part, rows, now)
    if not hits:
        return ""
    h = hits[-1]
    return (f"WARNING repeat part: {part} was already worked by {h.get('worker', '?')} (outcome: {h.get('outcome', '?')}, "
            f"ended {h.get('end', '?')}, note: {str(h.get('note', ''))[:100]}). Likely a stale or duplicate assignment: "
            f"call collatz_next_step with fresh:true before reading in (--force-repeat silences this).")


def _rows():
    try:
        return [json.loads(l) for l in (REPO / "log" / "workers.jsonl").read_text().splitlines() if l.strip()]
    except (OSError, ValueError):
        return []


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    argv = list(argv)
    cls = asked = claim = None
    if "--claim" in argv:
        i = argv.index("--claim")
        claim = argv[i + 1] if i + 1 < len(argv) else None
        del argv[i:i + 2]
    force = "--force-repeat" in argv
    argv = [x for x in argv if x != "--force-repeat"]
    if "--class" in argv:
        i = argv.index("--class")
        cls = argv[i + 1] if i + 1 < len(argv) else None
        del argv[i:i + 2]
        asked, cls = cls, ALIASES.get(cls, cls)
        if cls not in CLASSES:
            sys.exit(f"--class must be one of {'|'.join(CLASSES)} (aliases: critic=review, research=jump, lean=grind)")
    if len(argv) != 3:
        sys.exit(__doc__)
    worker, model, part = argv
    if not force:
        w = repeat_warning(part, _rows())
        if w:
            print(w)
    if cls:
        set_class(worker, cls)
    if claim is None and "/" not in part and (REPO / ".claims" / part).is_dir():
        claim = part
    if claim:
        if "/" in claim or claim in ("", ".", ".."):
            sys.exit("--claim must be a plain folder name under .claims/")
        set_claim(worker, claim)
    agent = find_agent(worker) or "?"
    act = REPO / "log" / "active.md"
    row = f"| {worker} | {model} | {agent} | {part} |\n"
    with locked(act):
        s = act.read_text() if act.exists() else "| Worker | Model | Agent ID | Part |\n|---|---|---|---|\n"
        s = "".join(l for l in s.splitlines(True) if not l.startswith(f"| {worker} |"))
        s = s.replace("|---|---|---|---|\n", "|---|---|---|---|\n" + row, 1)
        atomic_write(act, s)
    git("add", "--", str(act))
    git("commit", "-qm", f"begin: {worker} {part}", "--only", "--", str(act))
    print("registered:", row.strip(), f"(class {cls}{f', from alias {asked!r}' if asked != cls else ''})" if cls else "")


if __name__ == "__main__":
    main()
