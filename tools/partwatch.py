#!/usr/bin/env python3
"""Part watcher: polls the public parts list and reports only changes.

Every --every minutes it fetches the open+held parts (compact, see below; never shown to the model) and diffs it against log/parts_state.json:
  NEW      a part that wasn't there before (with status/holder: shows whether it was
           born already held, i.e. handed straight to its creator's agents)
  TAKEN    open -> held (who took it, and how long it was open as far as we saw)
  FREED    held -> open (a hold lapsed or was released)
  DONE     -> done
Every change line is appended to log/parts_changes.log with a UTC timestamp.

It exits (waking the coordinator) when an ACTIONABLE part appears: status open, not
held, no Lowered/Paused steer. Otherwise it exits after --max minutes with a summary
("looked N times at M parts; X changes"). Usage:
  python3 -I tools/partwatch.py [--every 2] [--max 60]
  python3 -I tools/partwatch.py --burst      # "closer look": every 30 s for 10 min
Adaptive: after any part change it polls every 30 s for 8 min (while fewer than 5 workers run), then back to --every.
Polls use the compact list (open+held only, ~16 KB gzip; was ~5.8 MB): `?status=open,held&fields=...`, plus a
~1 KB /api/collatz/part?id= lookup for each part that left open/held. --full forces the old full list; it is also
the fallback on any error and the first baseline. `--test` compares compact vs full once and prints bytes.
"""
import json, re, signal, sys, time, urllib.request, datetime, os

URL = "https://principia-math.com/api/collatz/parts"
HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.join(HERE, "..", "log", "parts_state.json")
CHLOG = os.path.join(HERE, "..", "log", "parts_changes.log")


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


COMPACT = URL + "?status=open,held&fields=id,status,holder,title,steer,work_type,position,goal,sources"
DETAIL = "https://principia-math.com/api/collatz/part?id="
BYTES = [0]  # bytes downloaded by the last poll (for --test / measuring)


def _get(url):
    import gzip
    req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1", "Accept": "application/json",
                                               "Accept-Encoding": "gzip"})
    with urllib.request.urlopen(req, timeout=60) as r:
        raw = r.read()
        BYTES[0] += len(raw)
        if r.headers.get("Content-Encoding") == "gzip":
            raw = gzip.decompress(raw)
    return json.loads(raw)


def fetch_full():
    return _get(URL)["parts"]


def fetch(state=None):
    """All parts as raw dicts. Compact path (~16 KB gzip instead of ~5.8 MB): fetch only open+held parts;
    parts we last saw open/held that are missing now get a per-part lookup (~1 KB each, usually done);
    done/retired parts not in the list are carried over from state as-is (already slim, marked _slim).
    A part born done/retired between two polls is not seen (it was never open). Falls back to the full
    list on any error, or when there is no state yet (first baseline)."""
    BYTES[0] = 0
    if "--full" in sys.argv or not state:
        return fetch_full()
    try:
        live = _get(COMPACT)["parts"]
        if not isinstance(live, list) or (live and not {"id", "status"} <= set(live[0])):
            raise ValueError("unexpected compact shape")
        seen = {p["id"] for p in live}
        out = list(live)
        for pid, c in state.items():
            if pid in seen or not isinstance(c, dict):
                continue
            if c.get("s") in ("open", "held"):
                out.append(_get(DETAIL + pid))  # it left open/held: find out where it went
            else:
                out.append(dict(c, id=pid, _slim=True))
        return out
    except Exception as e:
        print(f"PARTWATCH {now()}: compact fetch failed ({e}); using the full list")
        BYTES[0] = 0
        return fetch_full()


def slim(p):
    if p.get("_slim"):  # carried over from state by the compact fetch
        return {k: p.get(k) for k in ("s", "h", "t", "f", "pos")}
    st = p.get("steer") or ""
    flag = "lowered" if re.match(r"\s*(critic[^:]*:\s*)?lowered\b", st.lower()) else ("paused" if re.match(r"\s*(critic[^:]*:\s*)?(paused|retired)\b", st.lower()) else "")
    goal = (p.get("goal") or "").lower()
    if not flag and re.search(r"sole owner|please claim|reserved for|designate @?\w+|owner: @?\w+|for @\w+ to claim", goal):
        flag = "reserved"  # the task text names an owner; don't snipe it
    # 11 Dec 03:00 steer: Opus/Fable may take any work_type with a concrete constructive route (stated in
    # the first update), so the type is informational only
    return {"s": p.get("status"), "h": p.get("holder"), "t": (p.get("title") or "")[:90],
            "f": flag, "pos": p.get("position")}


def our_ids():
    """Our note/part ids and landed file names (NOTES.md + log/watch.json), to spot pickups."""
    import pathlib
    root = pathlib.Path(__file__).resolve().parent.parent
    txt = (root / "NOTES.md").read_text(errors="replace")
    ids = set(re.findall(r"\b(?:n-[0-9a-f]{10}|(?:lean|think|m)-[0-9a-f]{12})\b", txt))
    ids |= set(re.findall(r"Ledger/(\w{8,})\.lean", txt))
    try:
        ids |= set(json.load(open(root / "log" / "watch.json")).keys())
    except Exception:
        pass
    return ids


def pickup(p, ours):
    """Which of our ids a part's goal/sources/title cite (someone building on our work)."""
    if p.get("holder") == "mali":
        return []
    blob = json.dumps({k: p.get(k) for k in ("title", "goal", "sources", "steer")}, ensure_ascii=False)
    return sorted(i for i in ours if i in blob)


def arg(name, default):
    return float(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def _on_term(*_):
    print(f"PARTWATCH {now()}: stopped (other watcher fired); see log/parts_changes.log")
    sys.exit(0)


def main():
    signal.signal(signal.SIGTERM, _on_term)
    every, mx = arg("--every", 2), arg("--max", 60)
    if "--burst" in sys.argv:
        every, mx = 0.5, 10
    try:
        state = json.load(open(STATE))
    except Exception:
        state = {}
    first_seen_open = state.pop("_open_since", {})
    start, polls, changes, actionable = time.time(), 0, 0, []
    last_event = 0.0  # adaptive burst: poll every 30 s for 8 min after any NEW/FREED/DONE/TAKEN
    while True:
        try:
            parts = fetch(state)
        except Exception as e:
            print(f"PARTWATCH {now()}: fetch error {e}")
            parts = None
        if parts is not None:
            polls += 1
            cur = {p["id"]: slim(p) for p in parts}
            lines = []
            ours = our_ids()
            byid = {p["id"]: p for p in parts}
            if state:  # skip diff on the very first run (baseline)
                for pid, c in cur.items():
                    o = state.get(pid)
                    if o is None:
                        lines.append(f"NEW    {pid} [{c['s']}{' by '+c['h'] if c['h'] else ''}{' '+c['f'] if c['f'] else ''}] {c['t']}")
                        hit = pickup(byid.get(pid, {}), ours)
                        if hit:
                            lines.append(f"PICKUP {pid} cites our {', '.join(hit[:4])}: {c['t']}")
                        if c["s"] == "open" and not c["f"]:
                            actionable.append(pid)
                    elif o["s"] != c["s"] or o.get("h") != c.get("h"):
                        if o["s"] == "open" and c["s"] == "held":
                            since = first_seen_open.get(pid)
                            dur = f", open >= {int((time.time()-since)/60)} min" if since else ""
                            lines.append(f"TAKEN  {pid} by {c['h']}{dur}: {c['t']}")
                        elif o["s"] == "held" and c["s"] == "open":
                            lines.append(f"FREED  {pid} (was {o.get('h')}){' '+c['f'] if c['f'] else ''}: {c['t']}")
                            if not c["f"] and o.get("h") != "mali":  # ignore parts we released ourselves
                                actionable.append(pid)
                        elif c["s"] == "done":
                            lines.append(f"DONE   {pid} by {c.get('h') or o.get('h')}: {c['t']}")
                        else:
                            lines.append(f"CHANGE {pid} {o['s']}/{o.get('h')} -> {c['s']}/{c.get('h')}: {c['t']}")
            for pid, c in cur.items():
                if c["s"] == "open":
                    first_seen_open.setdefault(pid, time.time())
                else:
                    first_seen_open.pop(pid, None)
            state = cur
            if lines:
                last_event = time.time()
                changes += len(lines)
                with open(CHLOG, "a") as f:
                    for l in lines:
                        f.write(f"{now()} {l}\n")
            json.dump(dict(state, _open_since=first_seen_open), open(STATE, "w"))
            try:
                skip = {l.split()[0] for l in open("log/skip_parts.txt") if l.strip() and not l.startswith("#")}
            except Exception:
                skip = set()
            actionable = [a for a in actionable if a not in skip]
            if actionable:
                print(f"PARTWATCH {now()}: actionable open part(s): {', '.join(actionable)}")
                print("\n".join(lines))
                return
        if time.time() - start >= mx * 60:
            nopen = sum(1 for c in state.values() if isinstance(c, dict) and c.get("s") == "open")
            print(f"PARTWATCH {now()}: looked {polls}x at {len(state)} parts ({nopen} open); "
                  f"{changes} change(s) logged to log/parts_changes.log; nothing actionable")
            return
        time.sleep(30 if (time.time() - last_event < 480 and free_slots()) else every * 60)


def free_slots(limit=5):
    """True when fewer than `limit` workers are registered as running in log/active.md."""
    try:
        txt = open("log/active.md").read().split("## Running", 1)[1].split("\n## ", 1)[0]
    except Exception:
        return True
    rows = [l for l in txt.splitlines() if l.startswith("| ") and not l.startswith("| name") and not l.startswith("|---")]
    return len(rows) < limit


def selftest():
    """--test: compare the compact poll with the full list (state is read, never written)."""
    try:
        state = json.load(open(STATE))
    except Exception:
        state = {}
    state.pop("_open_since", None)
    full = {p["id"]: slim(p) for p in fetch_full()}
    fb = BYTES[0]
    comp = {p["id"]: slim(p) for p in fetch(state or full)}
    cb = BYTES[0]
    keys = ("s", "h", "f")
    bad = [pid for pid, c in full.items() if c["s"] in ("open", "held") and
           {k: c[k] for k in keys} != {k: comp.get(pid, {}).get(k) for k in keys}]
    gone = [pid for pid, c in comp.items() if c["s"] in ("open", "held") and full.get(pid, {}).get("s") != c["s"]]
    print(f"partwatch --test: full {fb} B, compact {cb} B ({fb / max(cb, 1):.0f}x less); "
          f"{sum(1 for c in full.values() if c['s'] in ('open', 'held'))} open/held parts; "
          f"mismatches {len(bad) + len(gone)}{': ' + ', '.join((bad + gone)[:5]) if bad or gone else ''}")
    return not (bad or gone)


if __name__ == "__main__":
    sys.exit(0 if selftest() else 1) if "--test" in sys.argv else main()
