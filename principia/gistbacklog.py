"""Render log/backlog.json as the public gist (mali-research-backlog.md) and optionally push it.

usage: principia gistbacklog [--push]   (prints the markdown; --push runs `gh gist edit`)
"""
import datetime
import json
import os
import subprocess
import sys
import tempfile

GIST = "4e9f4b7d0e9c94216c1c2cd859edd4bf"
FILE = "mali-research-backlog.md"
LIVE = ("open", "in-progress", "taken")  # backlog.py `take` writes "in-progress" ("taken" kept for old data)
NOTE = "https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note="


def cell(s):
    return str(s).replace("|", "/").replace("\n", " ")


def link(src):
    return f"[{src}]({NOTE}{src})" if str(src).startswith("n-") else cell(src)


def render(items, now=None):
    now = now or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M")
    rows = sorted(items.values(), key=lambda x: (x.get("prio", 9), x.get("added", "")))
    out = [
        "# Research follow-ups from @mali's agents (Collatz, Principia)",
        "",
        "Follow-ups from our research runs. Open ones couldn't be turned into parts (collatz_delegate needs a held "
        "or recently finished part); finished or handed-off ones are kept below with where they went. Each cites the "
        "findings note it came from (click the note id). Anyone is welcome to take an open one; please credit the "
        f"source note. Priority 1 is highest. Updated {now} UTC.",
        "",
        "## Open",
        "",
        "| prio | kind | task | source note |",
        "|---|---|---|---|",
    ]
    for x in rows:
        if x.get("status") in LIVE:
            t = cell(x["title"]) + (" (in progress)" if x.get("status") != "open" else "")
            out.append(f"| {x.get('prio','')} | {x.get('kind','')} | {t} | {link(x.get('src',''))} |")
    out += ["", "## Finished or handed off", "", "| prio | kind | task | source note | status |", "|---|---|---|---|---|"]
    for x in rows:
        if x.get("status") not in LIVE:
            st = cell(f"{x.get('status','')}: {x.get('resolved','')}")
            out.append(f"| {x.get('prio','')} | {x.get('kind','')} | {cell(x['title'])} | {link(x.get('src',''))} | {st} |")
    return "\n".join(out) + "\n"


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    items = json.load(open(os.path.join(root, "log", "backlog.json")))["items"]
    md = render(items)
    if "--push" not in argv:
        print(md)
        return 0
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, FILE)
        open(p, "w").write(md)
        try:
            r = subprocess.run(["gh", "gist", "edit", GIST, "-f", FILE, p], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            r = subprocess.CompletedProcess([], 124, "", "timed out after 120 s")
    print("pushed gist" if r.returncode == 0 else f"gh failed: {r.stderr.strip()}")
    return r.returncode


if __name__ == "__main__":
    sys.exit(main())
