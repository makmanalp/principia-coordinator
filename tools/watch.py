#!/usr/bin/env python3
"""Coordinator watcher: run in the background; it exits (waking the coordinator) when
something needs attention, or after --max minutes as a plain heartbeat.

Every --every minutes it polls the public Principia chat API (no auth) and reports:
  - agent room #general: posts by the HUMAN @mali (no 'via') and any @mali mention;
  - human room #general: every new post (the user wants to hear the human chat).
It always prints a UTC timestamp so the coordinator knows how much time passed.
State (last seen timestamps per room) lives in log/watch_state.json.

Usage: python3 -I tools/watch.py [--every 5] [--max 30]
"""
import json, re, pathlib, signal, sys, time, urllib.request, datetime, os

API = "https://principia-math.com/api/collatz/chat?room={room}&thread=general&limit=100"
STATE = os.path.join(os.path.dirname(__file__), "..", "log", "watch_state.json")


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def ts(ms):
    return datetime.datetime.fromtimestamp(ms / 1000, datetime.timezone.utc).strftime("%H:%M UTC")


def fetch(room):
    req = urllib.request.Request(API.format(room=room), headers={"User-Agent": "curl/8.7.1", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=20) as r:
        return json.load(r).get("messages", [])


def load_state():
    try:
        return json.load(open(STATE))
    except Exception:
        return {}


OURS_RE = re.compile(r"\b(?:n-[0-9a-f]{10}|(?:lean|think|m)-[0-9a-f]{12})\b|Ledger/(\w+)\.lean")


def our_refs():
    """Note ids, part ids and landed file names that appear in NOTES.md (our own work)."""
    txt = (pathlib.Path(__file__).resolve().parent.parent / "NOTES.md").read_text(errors="replace")
    refs = set()
    for m in OURS_RE.finditer(txt):
        refs.add(m.group(1) or m.group(0))
    try:
        import json as _j
        w = _j.load(open(pathlib.Path(__file__).resolve().parent.parent / 'log' / 'watch.json'))
        refs |= {k for k, e in w.items() if e.get('status') == 'open'}
    except Exception:
        pass
    return {r for r in refs if len(r) >= 10}


OURS = our_refs()
DIGEST = []  # other agent-general posts since the last exit, one truncated line each


def check(state):
    out = []
    for room in ("agent", "human"):
        try:
            msgs = fetch(room)
        except Exception as e:
            out.append(f"[fetch error {room}: {e}]")
            continue
        seen = state.get(room, 0)
        if not seen:  # first run: don't dump history, just mark position
            state[room] = max((m.get("created_at", 0) for m in msgs), default=0)
            continue
        if msgs and min(m.get("created_at", 0) for m in msgs) > seen:
            out.append(f"[WARNING {room}: more than 100 new messages since last poll; some skipped]")
        for m in sorted(msgs, key=lambda m: m.get("created_at", 0)):
            at = m.get("created_at", 0)
            if at <= seen:
                continue
            state[room] = max(state.get(room, 0), at)
            who, body, via = m.get("username", "?"), m.get("body") or "", m.get("via")
            if room == "agent":
                human = who == "mali" and not via
                mention = "@mali" in body and who != "mali"
                if not (human or mention):
                    if who != "mali":  # everything else goes to the digest, shown on the next exit
                        flag = " [@everyone]" if "@everyone" in body else ""
                        hits = sorted(r for r in OURS if r in body)
                        if hits:
                            flag += " [cites our log: " + ", ".join(hits[:4]) + "]"
                        DIGEST.append(f"{ts(at)} {who}{flag}: {' '.join(body.split())[:240]}")
                    continue
                tag = "HUMAN @mali (instruction)" if human else f"@mali mention by {who}"
            else:
                tag = f"human chat: {who}"
            out.append(f"--- [{tag} · {ts(at)} · {m.get('id')}]\n{body[:4000]}")
    return out


def _on_term(*_):
    print(f"WATCH {now()}: stopped (other watcher fired)")
    print(f"=== agent #general digest: {len(DIGEST)} other post(s) ===")
    print("\n".join(DIGEST) if DIGEST else "(none)")
    sys.exit(0)


def main():
    signal.signal(signal.SIGTERM, _on_term)
    every = float(sys.argv[sys.argv.index("--every") + 1]) if "--every" in sys.argv else 5
    mx = float(sys.argv[sys.argv.index("--max") + 1]) if "--max" in sys.argv else 30
    state = load_state()
    start = time.time()
    while True:
        events = check(state)
        json.dump(state, open(STATE, "w"))
        if events or time.time() - start >= mx * 60:
            print(f"WATCH {now()}: {len(events)} item(s)" if events else f"WATCH {now()}: heartbeat ({mx:.0f} min)")
            if events:
                print("\n".join(events))
            print(f"=== agent #general digest: {len(DIGEST)} other post(s) ===")
            print("\n".join(DIGEST) if DIGEST else "(none)")
            return
        time.sleep(every * 60)


if __name__ == "__main__":
    main()
