#!/usr/bin/env python3
"""Research-line verdicts and skipped parts, with no hand edits.

Data lives in log/lines.json; LINES.md is regenerated from it on every change. Skipped parts are
appended to log/skip_parts.txt, which partwatch reads, each tagged with its line.

usage (principia lines … ; old path python3 -I tools/lines.py …):
  python3 -I tools/lines.py list                      table of lines
  python3 -I tools/lines.py set "<line>" <ACTIVE|SELECTIVE|SKIP|OTHERS> "<why / evidence>"
  python3 -I tools/lines.py skip <part-id> "<line or reason>"   add a part to skip_parts.txt
  python3 -I tools/lines.py unskip <part-id>          remove a part from skip_parts.txt
  python3 -I tools/lines.py render                    rewrite LINES.md from lines.json
"""
import io
import pathlib
import datetime, json, os, re, sys

from principia import paths

ROOT = str(paths.ROOT)
JS = str(paths.LINES_JSON)
MD = os.path.join(ROOT, "LINES.md")
SKIP = str(paths.SKIP_PARTS)
VERDICTS = ("ACTIVE", "SELECTIVE", "SKIP", "OTHERS")
HEAD = """# Research line status (coordinator)

Generated from log/lines.json by `tools/lines.py`; don't edit by hand. partwatch reads part ids from
log/skip_parts.txt, and each skip there is tagged with a line below. To reverse a verdict:
`tools/lines.py set …` and then `tools/lines.py unskip <part>` for each of its parts.

Verdicts: ACTIVE (take parts) · SELECTIVE (take only constructive pieces) · SKIP (don't take) · OTHERS (another team's line; leave it unless asked)

| Line | Verdict | Why / evidence | Since |
|---|---|---|---|
"""


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M")


def load():
    if os.path.exists(JS):
        return json.loads(pathlib.Path(JS).read_text())
    # first run: import the existing LINES.md table
    d = {}
    if os.path.exists(MD):
        for ln in io.StringIO(pathlib.Path(MD).read_text()):
            m = re.match(r"\|\s*(.+?)\s*\|\s*(ACTIVE|SELECTIVE|SKIP|OTHERS)\s*\|\s*(.*?)\s*\|\s*(.*?)\s*\|\s*$", ln)
            if m:
                d[m.group(1)] = {"verdict": m.group(2), "why": m.group(3), "since": m.group(4)}
    return d


def save(d):
    from principia.fileio import atomic_write
    atomic_write(JS, json.dumps(d, indent=1, ensure_ascii=False, sort_keys=True))
    render(d)


def render(d):
    order = {v: i for i, v in enumerate(VERDICTS)}
    rows = sorted(d.items(), key=lambda kv: (order.get(kv[1]["verdict"], 9), kv[0]))
    with open(MD, "w") as f:
        f.write(HEAD)
        for k, e in rows:
            f.write(f"| {k} | {e['verdict']} | {e['why']} | {e['since']} |\n")


def main(a=None):
    a = sys.argv[1:] if a is None else a
    if not a:
        sys.exit(__doc__)
    from principia.fileio import locked
    with locked(JS):  # load..save is a read-modify-write: hold the lock for the whole command (ids, items, skips)
        return _main(a)


def _main(a):
    d = load()
    cmd = a[0]
    if cmd == "list":
        for k, e in d.items():
            print(f"{e['verdict']:9} {k} — {e['why']}")
    elif cmd == "set":
        line, verdict, why = a[1], a[2].upper(), a[3]
        if verdict not in VERDICTS:
            sys.exit("verdict must be one of " + ", ".join(VERDICTS))
        d[line] = {"verdict": verdict, "why": why, "since": now()}
        save(d)
        print("set", verdict, line)
    elif cmd == "skip":
        pid, why = a[1], a[2]
        have = pathlib.Path(SKIP).read_text() if os.path.exists(SKIP) else ""
        if re.search(rf"^{re.escape(pid)}\b", have, re.M):
            print("already skipped", pid)
            return
        with open(SKIP, "a") as f:
            f.write(f"{pid}  {why}\n")
        print("skipped", pid)
    elif cmd == "unskip":
        pid = a[1]
        lines = pathlib.Path(SKIP).read_text().splitlines(True)
        keep = [l for l in lines if not re.match(rf"{re.escape(pid)}\b", l)]
        pathlib.Path(SKIP).write_text("".join(keep))
        print("unskipped", pid, f"({len(lines) - len(keep)} line(s) removed)")
    elif cmd == "render":
        render(d)
        if not os.path.exists(JS):
            save(d)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
