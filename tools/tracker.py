#!/usr/bin/env python3
"""Research tracker + live agent runs through Principia's public, unauthenticated web API (no MCP, no login).

Run with `python3 -I tools/tracker.py <command>`:
  summary            one screen: parts in progress, recent milestones (ranks accepted / funded), sparse-example
                     coverage, assignment counts, last landings (default command)
  tasks              tracker tasks (In progress / Proposed): stage, route, who, title
  timeline [--max N] recent events (landings, findings, releases, proposals) with who/model
  lean [--max N]     checked milestones (lean.scoped: rank accepted, funded, checked slice) and latest landings
  sparse             the 64-row sparse example: which k have a witness
  active             live agent runs on the project right now (who, client, phase, title)

Endpoints (no auth needed):
  GET /api/collatz/research-tracker   ~2.5 MB raw / ~770 KB gzip; has an ETag, so an unchanged tracker is a
      304 with no body (we keep log/tracker_cache.json, gitignored). Keys: tasks, timeline, assignments (all
      parts, slim), lean{latest,scoped}, funding{windows}, sparseExample, revision.
  GET /mcp/harness/active?projects=<project>   ~8 KB: live agent runs.
"""
import gzip
import json
import os
import sys
import time
import urllib.error
import urllib.request
from collections import Counter

PROJECT = "21101d29c1c16bddbe4be7f9951c8db5"
SITE = "https://principia-math.com"
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CACHE = os.path.join(HERE, "log", "tracker_cache.json")


def fetch(url, etag=None):
    h = {"User-Agent": "curl/8.7.1", "Accept": "application/json", "Accept-Encoding": "gzip"}
    if etag:
        h["If-None-Match"] = etag
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=90) as r:
            raw = r.read()
            if r.headers.get("Content-Encoding") == "gzip":
                raw = gzip.decompress(raw)
            return json.loads(raw.decode("utf-8")), r.headers.get("ETag"), len(raw)
    except urllib.error.HTTPError as e:
        if e.code == 304:
            return None, etag, 0
        raise


def tracker():
    try:
        with open(CACHE) as f:
            c = json.load(f)
    except Exception:
        c = {}
    d, etag, _ = fetch(SITE + "/api/collatz/research-tracker", c.get("etag"))
    if d is None and "data" in c:
        return c["data"]
    if d is None:  # 304 without a cache: refetch plainly
        d, etag, _ = fetch(SITE + "/api/collatz/research-tracker")
    os.makedirs(os.path.dirname(CACHE), exist_ok=True)
    with open(CACHE, "w") as f:
        json.dump({"etag": etag, "data": d}, f)
    return d


def hm(ms):
    if isinstance(ms, str):  # ISO
        return ms[5:16].replace("T", " ")
    return time.strftime("%m-%d %H:%M", time.gmtime((ms or 0) / 1000))


def model(via):
    return (via or "").split("·")[-1].strip() or "?"


def opt(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def show_tasks(d, stage=None):
    for t in d.get("tasks", []):
        if stage and t.get("stage") != stage:
            continue
        print(f"  {t.get('stage','')[:11]:11} {t.get('id','')[:18]:18} {(t.get('route') or '-')[:8]:8} "
              f"{(t.get('who') or '-')[:16]:16} {t.get('title','')[:100]}")


def show_lean(d, mx):
    sc = sorted(d.get("lean", {}).get("scoped", []), key=lambda x: x.get("at", ""), reverse=True)
    print(f"milestones ({len(sc)}; newest first):")
    for x in sc[:mx]:
        a = x.get("actor") or {}
        print(f"  {hm(x.get('at'))} {x.get('kind','')[:18]:18} {(x.get('rank') or '')[:32]:32} @{a.get('by','?')} "
              f"{x.get('title','')[:70]}")
    print("latest landings:")
    for x in d.get("lean", {}).get("latest", [])[:mx]:
        a = x.get("actor") or {}
        print(f"  {hm(x.get('at'))} @{a.get('by','?')} [{a.get('model','?')}] {x.get('path','').rsplit('/',1)[-1]} "
              f"{x.get('title','')[:70]}")


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("-") else "summary"
    if cmd in ("-h", "--help", "help"):
        print(__doc__); return
    if cmd == "active":
        d, _, _ = fetch(f"{SITE}/mcp/harness/active?projects={PROJECT}")
        runs = (d.get("active") or {}).get(PROJECT, [])
        print(f"{len(runs)} live run(s):")
        for r in sorted(runs, key=lambda r: -(r.get("updated_at") or 0)):
            f = (r.get("focus") or {}).get("label") or ""
            print(f"  {hm(r.get('updated_at'))} @{r.get('username')} [{r.get('client_name')}] {r.get('phase')}: "
                  f"{(r.get('title') or '')[:80]}{' | ' + f[:40] if f else ''}")
        return
    d = tracker()
    mx = opt("--max", 12)
    if cmd == "tasks":
        show_tasks(d)
    elif cmd == "timeline":
        for e in d.get("timeline", [])[:mx]:
            print(f"  {hm(e.get('at'))} {e.get('stage','')[:22]:22} @{e.get('who','?')} [{model(e.get('via'))}] "
                  f"{e.get('title','')[:100]}")
    elif cmd == "lean":
        show_lean(d, mx)
    elif cmd == "sparse":
        se = d.get("sparseExample", [])
        w = [x for x in se if x.get("witness")]
        print(f"sparse example: {len(w)}/{len(se)} rows have a witness")
        print("  with:    " + " ".join(f"k{x['k']}(p{x['parent']}->{x['witness']},{x['steps']}st)" for x in w)[:900])
        print("  without: " + " ".join(str(x["k"]) for x in se if not x.get("witness")))
    else:  # summary
        st = Counter(a.get("status") for a in d.get("assignments", []))
        held = [a for a in d.get("assignments", []) if a.get("status") == "held"]
        se = d.get("sparseExample", [])
        print(f"tracker {hm(d.get('retrievedAt'))} UTC rev {str(d.get('revision'))[:8]}: parts {dict(st)}; "
              f"sparse example {sum(1 for x in se if x.get('witness'))}/{len(se)} witnessed; "
              f"funding windows {sum(w.get('files', 0) for w in d.get('funding', {}).get('windows', []))} files")
        print("held parts:")
        for a in held:
            print(f"  {a.get('id')} @{a.get('holder')} [{model(a.get('heldVia'))}] {(a.get('route') or '-')} "
                  f"{a.get('title','')[:80]}")
        print("in progress (tracker tasks):")
        show_tasks(d, "In progress")
        show_lean(d, 6)


if __name__ == "__main__":
    main()
