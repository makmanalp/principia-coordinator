#!/usr/bin/env python3
"""Research tracker + live agent runs through Principia's public, unauthenticated web API (no MCP, no login).

Run with `principia tracker <command>` (old path: python3 -I tools/tracker.py):
  summary            one screen: parts in progress, recent milestones (ranks accepted / funded), sparse-example
                     coverage, assignment counts, last landings (default command)
  tasks              tracker tasks (In progress / Proposed): stage, route, who, title
  timeline [--max N] recent events (landings, findings, releases, proposals) with who/model
  lean [--max N]     checked milestones (lean.scoped: rank accepted, funded, checked slice) and latest landings
  sparse             the 64-row sparse example: which k have a witness
  active             live agent runs on the project right now (who, client, phase, title)
  grid [--ranks N] [--rank SUBSTR]
                     the website's per-row/per-height funding grid, one block per rank (newest N ranks with case
                     data, default 3): rows 224/303/314 x heights 1..41 + tail; # funded, + listed but partial, . open
  case <row-height> [--rank SUBSTR]
                     one tile (e.g. 314-1, 314-tail): its status, statement and Lean receipt on each rank that lists it

Endpoints (no auth needed):
  GET /api/collatz/research-tracker   ~2.5 MB raw / ~770 KB gzip; has an ETag, so an unchanged tracker is a
      304 with no body (we keep log/tracker_cache.json, gitignored). Keys: tasks, timeline, assignments (all
      parts, slim), lean{latest,scoped}, funding{windows}, sparseExample, revision.
  GET /mcp/harness/active?projects=<project>   ~8 KB: live agent runs.
"""
import json
import os
import sys
import time
from collections import Counter

from principia import api, paths

CACHE = str(paths.TRACKER_CACHE)
ARGV = []


def tracker():
    try:
        with open(CACHE) as f:
            c = json.load(f)
    except Exception:
        c = {}
    d, etag = api.research_tracker(c.get("etag"))
    if d is None and "data" in c:
        return c["data"]
    if d is None:  # 304 without a cache: refetch plainly
        d, etag = api.research_tracker()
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
    return int(ARGV[ARGV.index(name) + 1]) if name in ARGV else default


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


ROWS = ("224", "303", "314")
HEIGHTS = [str(h) for h in range(1, 42)] + ["tail"]


def rank_states(d):
    """{rank: newest scoped entry carrying case data}, newest rank first."""
    best = {}
    for x in d.get("lean", {}).get("scoped", []):
        if not x.get("cases"):
            continue
        r = x.get("rank") or "?"
        if r not in best or x.get("at", "") > best[r].get("at", ""):
            best[r] = x
    return sorted(best.items(), key=lambda kv: kv[1].get("at", ""), reverse=True)


def tile(x, case):
    if case in (x.get("fundedCases") or []):
        return "#"
    if case in (x.get("cases") or []):
        return "+"
    return "."


def show_grid(d, nranks, rsub):
    allr = rank_states(d)
    universe = {c for _, x in allr for c in x.get("cases") or []}
    ranks = [(r, x) for r, x in allr if not rsub or rsub.lower() in r.lower()][:nranks]
    print("     h: " + "".join(h[-1] if h != "tail" else "T" for h in HEIGHTS)
          + "   (# funded, + listed/partial, . open, blank = not a case; height digits are mod 10, T = tail)")
    for r, x in ranks:
        a = x.get("actor") or {}
        print(f"{r}  [{x.get('kind','')}, {hm(x.get('at'))} UTC, @{a.get('by','?')}]")
        for row in ROWS:
            line = "".join(tile(x, f"{row}-{h}") if f"{row}-{h}" in universe else " " for h in HEIGHTS)
            print(f"   {row}: {line}")
        print(f"   {x.get('title','')[:110]}")


def show_case(d, case, rsub):
    for r, x in rank_states(d):
        if rsub and rsub.lower() not in r.lower():
            continue
        if case not in (x.get("cases") or []):
            continue
        st = {"#": "funded", "+": "listed (partial)"}.get(tile(x, case), "open")
        print(f"{r}: {st}  [{hm(x.get('at'))} UTC] {x.get('theorem','')}")
        s = (x.get("caseStatements") or {}).get(case)
        if s:
            print(f"   {s[:400]}")


def main(argv=None):
    ARGV[:] = sys.argv[1:] if argv is None else list(argv)
    cmd = ARGV[0] if ARGV and not ARGV[0].startswith("-") else "summary"
    if cmd in ("-h", "--help", "help"):
        print(__doc__); return
    if cmd == "active":
        d = api.harness_active()
        runs = (d.get("active") or {}).get(api.project(), [])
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
    elif cmd == "grid":
        show_grid(d, opt("--ranks", 3), ARGV[ARGV.index("--rank") + 1] if "--rank" in ARGV else None)
    elif cmd == "case":
        show_case(d, ARGV[1] if len(ARGV) > 1 else "314-1",
                  ARGV[ARGV.index("--rank") + 1] if "--rank" in ARGV else None)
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
