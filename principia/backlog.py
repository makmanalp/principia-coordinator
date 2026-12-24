#!/usr/bin/env python3
"""Research backlog: follow-ups from our research runs that couldn't be delegated yet.

Data lives in log/backlog.json; BACKLOG.md is regenerated on every change. collatz_delegate needs a
held part, so hold-free research workers park their task drafts here. When one of our workers holds
any part, the coordinator can have it delegate the top items (`./p backlog next`). A lone idea
can also be run by one of our own workers hold-free.

usage (old path tools/backlog.py still works):
  ./p backlog add <kind> "<title>" --src <n-id or file> [--draft <path>] [--why "<chain>"] [--prio 1-3]
        kind: lean | thinking | review
  ./p backlog list [--all] [--grep <text>]   (--all adds done items with their resolution, cut to 100
        chars; --grep matches title or resolution, case-insensitive; BACKLOG.md carries the full resolution)
  ./p backlog show <id>       print one item in full
  ./p backlog next [k]        top k open items (default 3), to hand to a part-holder
  ./p backlog take <id> "<who: worker name or part id>"   (next/list skip it)
  ./p backlog edit <id> [--title "<new>"] [--append "<text>"] [--why "<text>"] [--prio 1-3] [--kind lean|thinking|review] [--src <s>]
        (--append adds " <text>" to the title; the rest replace; works on open, taken and done items)
  ./p backlog done <id> "<how: delegated as <part-id> / ran as <worker> / dropped (why)>"
"""
import pathlib
import datetime, json, os, sys

from principia import paths

ROOT = str(paths.ROOT)
JS = str(paths.BACKLOG_JSON)
MD = os.path.join(ROOT, "BACKLOG.md")


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M")


def load():
    return json.loads(pathlib.Path(JS).read_text()) if os.path.exists(JS) else {"next_id": 1, "items": {}}


def save(d):
    from principia.fileio import atomic_write
    atomic_write(JS, json.dumps(d, indent=1, ensure_ascii=False, sort_keys=True))
    with open(MD, "w") as f:
        f.write("# Research backlog (generated from log/backlog.json by tools/backlog.py; don't edit)\n\n"
                "Follow-ups from our research runs that haven't been delegated or run yet. Priority 1 is highest.\n\n"
                "| id | prio | kind | title | source | draft | status |\n|---|---|---|---|---|---|---|\n")
        for k, e in sorted(d["items"].items(), key=lambda kv: (kv[1]["status"] != "open", kv[1]["prio"], int(kv[0]))):
            f.write(f"| {k} | {e['prio']} | {e['kind']} | {e['title']} | {e['src']} | {e.get('draft','')} | "
                    f"{status_text(e)} |\n")


def status_text(e, width=None):
    """'status: resolution' (resolution cut to width chars with an ellipsis); shared by list and BACKLOG.md."""
    r = e.get("resolved") or ""
    if width and len(r) > width:
        r = r[: width - 1] + "…"
    return e["status"] + (": " + r if r else "")


def matches(e, text):
    return text.lower() in (e["title"] + " " + (e.get("resolved") or "")).lower()


def opt(a, name, default=""):
    return a[a.index(name) + 1] if name in a else default


def main(a=None):
    a = sys.argv[1:] if a is None else a
    if not a:
        sys.exit(__doc__)
    from principia.fileio import locked
    with locked(JS):  # load..save is a read-modify-write: hold the lock for the whole command (ids, items, skips)
        return _main(a)


def find(d, a):
    """The id argument of take/show/done, or exit 1 with one line."""
    if len(a) < 2:
        sys.exit(f"{a[0]}: give an item id")
    if a[1] not in d["items"]:
        sys.exit(f"no backlog item {a[1]}")
    return a[1]


def _main(a):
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
        if cmd == "list" and "--grep" in a:
            items = [(k, e) for k, e in items if matches(e, opt(a, "--grep"))]
        items.sort(key=lambda kv: (kv[1]["prio"], int(kv[0])))
        if cmd == "next":
            items = items[: int(a[1]) if len(a) > 1 else 3]
        for k, e in items:
            print(f"#{k} p{e['prio']} [{e['kind']}] {e['title']}  (src {e['src']}; draft {e.get('draft') or '-'}; {status_text(e, 100)})")
    elif cmd == "show":
        k = find(d, a)
        e = d["items"][k]
        print(f"#{k} p{e['prio']} [{e['kind']}] {e['title']}\nsrc: {e['src']}\ndraft: {e.get('draft') or '-'}\n"
              f"why: {e.get('why') or '-'}\nadded: {e.get('added') or '-'}\nstatus: {status_text(e)}")
    elif cmd == "take":  # mark an item as being worked on (hold-free run or delegated): `next` skips it
        k = find(d, a)
        d["items"][k]["status"] = "in-progress"
        d["items"][k]["resolved"] = (a[2] if len(a) > 2 else "") + f" ({now()})"
        save(d); print("taken", k)
    elif cmd == "edit":
        if len(a) < 2 or a[1] not in d["items"]:
            sys.exit(f"edit: unknown id {a[1] if len(a) > 1 else ''!r}")
        k, e, rest = a[1], d["items"][a[1]], a[2:]
        flags = ("--title", "--append", "--why", "--prio", "--kind", "--src")
        if not any(f in rest for f in flags):
            sys.exit("edit: give at least one of " + " ".join(flags))
        for f in flags:
            if f in rest and rest.index(f) + 1 >= len(rest):
                sys.exit(f"edit: {f} needs a value")
        if "--kind" in rest and opt(rest, "--kind") not in ("lean", "thinking", "review"):
            sys.exit("kind: lean | thinking | review")
        if "--prio" in rest and opt(rest, "--prio") not in ("1", "2", "3"):
            sys.exit("prio: 1-3")
        if "--title" in rest:
            e["title"] = opt(rest, "--title")
        if "--append" in rest:
            e["title"] += " " + opt(rest, "--append")
        for f in ("why", "kind", "src"):
            if "--" + f in rest:
                e[f] = opt(rest, "--" + f)
        if "--prio" in rest:
            e["prio"] = int(opt(rest, "--prio"))
        save(d); print("edited", k)
    elif cmd == "done":
        k = find(d, a)
        d["items"][k]["status"] = "done"; d["items"][k]["resolved"] = (a[2] if len(a) > 2 else "") + f" ({now()})"
        save(d); print("closed", k)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
