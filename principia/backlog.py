#!/usr/bin/env python3
"""Research backlog: follow-ups from our research runs that couldn't be delegated yet.

Data lives in log/backlog.json; BACKLOG.md is regenerated on every change. collatz_delegate needs a
held part, so hold-free research workers park their task drafts here. When one of our workers holds
any part, the coordinator can have it delegate the top items (`tools/backlog.py next`). A lone idea
can also be run by one of our own workers hold-free.

usage (principia backlog … ; old path python3 -I tools/backlog.py …):
  python3 -I tools/backlog.py add <kind> "<title>" --src <n-id or file> [--draft <path>] [--why "<chain>"] [--prio 1-3]
        kind: lean | thinking | review
  python3 -I tools/backlog.py list [--all]
  python3 -I tools/backlog.py next [k]        top k open items (default 3), to hand to a part-holder
  python3 -I tools/backlog.py take <id> "<who: worker name or part id>"   (next/list skip it)
  python3 -I tools/backlog.py done <id> "<how: delegated as <part-id> / ran as <worker> / dropped (why)>"
"""
import datetime, json, os, sys

from principia import paths

ROOT = str(paths.ROOT)
JS = str(paths.BACKLOG_JSON)
MD = os.path.join(ROOT, "BACKLOG.md")


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M")


def load():
    return json.load(open(JS)) if os.path.exists(JS) else {"next_id": 1, "items": {}}


def save(d):
    tmp = JS + ".tmp"
    json.dump(d, open(tmp, "w"), indent=1, ensure_ascii=False, sort_keys=True)
    os.replace(tmp, JS)
    with open(MD, "w") as f:
        f.write("# Research backlog (generated from log/backlog.json by tools/backlog.py; don't edit)\n\n"
                "Follow-ups from our research runs that haven't been delegated or run yet. Priority 1 is highest.\n\n"
                "| id | prio | kind | title | source | draft | status |\n|---|---|---|---|---|---|---|\n")
        for k, e in sorted(d["items"].items(), key=lambda kv: (kv[1]["status"] != "open", kv[1]["prio"], int(kv[0]))):
            f.write(f"| {k} | {e['prio']} | {e['kind']} | {e['title']} | {e['src']} | {e.get('draft','')} | "
                    f"{e['status']}{(': ' + e['resolved']) if e.get('resolved') else ''} |\n")


def opt(a, name, default=""):
    return a[a.index(name) + 1] if name in a else default


def main(a=None):
    a = sys.argv[1:] if a is None else a
    if not a:
        sys.exit(__doc__)
    d = load()
    cmd = a[0]
    if cmd == "add":
        kind, title = a[1], a[2]
        if kind not in ("lean", "thinking", "review"):
            sys.exit("kind: lean | thinking | review")
        i = str(d["next_id"]); d["next_id"] += 1
        d["items"][i] = {"kind": kind, "title": title, "src": opt(a, "--src"), "draft": opt(a, "--draft"),
                         "why": opt(a, "--why"), "prio": int(opt(a, "--prio", "2")), "status": "open",
                         "added": now()}
        save(d); print("added", i)
    elif cmd in ("list", "next"):
        items = [(k, e) for k, e in d["items"].items() if "--all" in a or e["status"] == "open"]
        items.sort(key=lambda kv: (kv[1]["prio"], int(kv[0])))
        if cmd == "next":
            items = items[: int(a[1]) if len(a) > 1 else 3]
        for k, e in items:
            print(f"#{k} p{e['prio']} [{e['kind']}] {e['title']}  (src {e['src']}; draft {e.get('draft') or '-'}; {e['status']})")
    elif cmd == "take":  # mark an item as being worked on (hold-free run or delegated): `next` skips it
        k = a[1]
        d["items"][k]["status"] = "in-progress"
        d["items"][k]["resolved"] = (a[2] if len(a) > 2 else "") + f" ({now()})"
        save(d); print("taken", k)
    elif cmd == "done":
        k = a[1]
        d["items"][k]["status"] = "done"; d["items"][k]["resolved"] = (a[2] if len(a) > 2 else "") + f" ({now()})"
        save(d); print("closed", k)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
