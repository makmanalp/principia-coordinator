"""Workers run this right after taking and claiming their part (collatz_next_step, mkdir .claims/<id>): registers them in log/active.md (name, model, own agent
id, part), so the coordinator doesn't have to.

usage: principia begin <Worker> <Opus|Fable|Sonnet> <part-id|"description"> [--class grind|jump|lit|review|blind|audit|synthesis]
  (old path: python3 -I tools/begin.py <Worker> <Opus|Fable|Sonnet> <part-id|"description">)
  --class aliases: critic=review, research=jump (the recorded class is printed), lean=grind
  --force-repeat   silence the repeat-part warning (printed, never blocking, when log/workers.jsonl shows this
                   part finished or released by a worker in the last 24 h: ask `collatz_next_step` with fresh:true)
"""
import datetime, json, sys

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
    cls = asked = None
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
    print("registered:", row.strip(), f"(class {cls}{f', from alias {asked!r}' if asked != cls else ''})" if cls else "")


if __name__ == "__main__":
    main()
