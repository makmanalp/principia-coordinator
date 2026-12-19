#!/usr/bin/env python3
"""Watch list for our posted notes (log/watch.json).

usage (principia watchlist … ; old path python3 -I tools/watchnotes.py …):
  python3 -I tools/watchnotes.py add <n-id> "<topic>" [--asks "<who/what>"]
  python3 -I tools/watchnotes.py list [--all]       open entries (or all)
  python3 -I tools/watchnotes.py done <n-id> ["<how it resolved>"]
  python3 -I tools/watchnotes.py match <file>       watched ids found in a spilled list_notifications
                                                     (or any text/JSON) file, one line per hit
  python3 -I tools/watchnotes.py ids                open ids, space-separated (used by tools/watch.py)

`principia watch` flags agent-chat posts that cite a watched id ("cites our log"). Replies posted as
notes: `principia note <n-id> --cited-by --chat` (public note endpoint); `match <file>` still scans a
spilled list_notifications or any text file.
"""
import pathlib
import datetime, json, os, re, sys

from principia import paths
from principia.litkit import curie

ROOT = str(paths.ROOT)
PATH = str(paths.WATCH_JSON)
NID = re.compile(rf"^{curie.NOTE_ID}$")


def load():
    if not os.path.exists(PATH):
        return {}
    return json.loads(pathlib.Path(PATH).read_text())


def save(d):
    tmp = PATH + ".tmp"
    with open(tmp, "w") as f:
        json.dump(d, f, indent=1, ensure_ascii=False, sort_keys=True)
    os.replace(tmp, PATH)


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M")


def main(a=None):
    a = sys.argv[1:] if a is None else a
    if not a:
        sys.exit(__doc__)
    d = load()
    cmd = a[0]
    if cmd == "add":
        nid, topic = a[1], a[2]
        if not NID.match(nid):
            sys.exit("bad note id")
        asks = a[a.index("--asks") + 1] if "--asks" in a else ""
        d[nid] = {"topic": topic, "asks": asks, "added": d.get(nid, {}).get("added", now()),
                  "status": "open"}
        save(d)
        print("watching", nid)
    elif cmd == "done":
        nid = a[1]
        if nid not in d:
            sys.exit("not watched")
        d[nid]["status"] = "done"
        d[nid]["resolved"] = (a[2] if len(a) > 2 else "") + f" ({now()})"
        save(d)
        print("closed", nid)
    elif cmd == "list":
        allx = "--all" in a
        for nid, e in sorted(d.items(), key=lambda kv: kv[1].get("added", "")):
            if allx or e.get("status") == "open":
                asks = f"  asks: {e['asks']}" if e.get("asks") else ""
                print(f"{nid}  [{e.get('status')}] {e.get('topic')}{asks}")
    elif cmd == "ids":
        print(" ".join(k for k, e in d.items() if e.get("status") == "open"))
    elif cmd == "match":
        txt = pathlib.Path(a[1]).read_text(errors="replace")
        for nid, e in d.items():
            if e.get("status") != "open":
                continue
            for m in re.finditer(re.escape(nid), txt):
                ctx = txt[max(0, m.start() - 160): m.end() + 160].replace("\n", " ")
                print(f"{nid} ({e.get('topic')}): …{ctx}…")
                break
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
