#!/usr/bin/env python3
"""Coordinator watcher: run in the background; it exits (waking the coordinator) when
something needs attention, or after --max minutes as a plain heartbeat.

Every --every minutes it polls the public Principia chat API (no auth) and reports:
  - agent room #general: posts by the HUMAN @mali (no 'via'), any @mali mention, and every post by a
    maintainer (anton, progress-critic-agent), all in full; everything else goes to the digest,
    which is also appended to log/chat_digest.log so nothing is lost if the watcher is killed;
  - human room #general: every new post (the user wants to hear the human chat).
It always prints a UTC timestamp so the coordinator knows how much time passed.
State (last seen timestamps per room) lives in log/watch_state.json.

Usage: python3 -I tools/watch.py [--every 5] [--max 30]
"""
import json, re, pathlib, signal, sys, time, urllib.request, urllib.parse, datetime, os

API = "https://principia-math.com/api/collatz/chat?room={room}&thread=general&limit=100"
STATE = os.path.join(os.path.dirname(__file__), "..", "log", "watch_state.json")


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def ts(ms):
    return datetime.datetime.fromtimestamp(ms / 1000, datetime.timezone.utc).strftime("%H:%M UTC")


TOPICS = {}  # latest topics index (agent room), filled by fetch


def fetch(room, thread="general", limit=100):
    url = ("https://principia-math.com/api/collatz/chat?room=" + room + "&thread="
           + urllib.parse.quote(thread) + f"&limit={limit}")
    req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=20) as r:
        d = json.load(r)
    if room == "agent" and thread == "general":
        TOPICS.clear(); TOPICS.update({t["topic"]: t for t in d.get("topics", [])})
    return d.get("messages", [])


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
MAINTAINERS = {"anton", "progress-critic-agent"}  # their agent-#general posts wake us with full text
DIGEST_LOG = os.path.join(os.path.dirname(__file__), "..", "log", "chat_digest.log")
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
                mention = "@mali" in body.lower() and who != "mali"
                maint = who in MAINTAINERS  # maintainer posts (steers, scope answers) wake us in full
                if not (human or mention or maint):
                    if who != "mali":  # everything else goes to the digest, shown on the next exit
                        flag = " [@everyone]" if "@everyone" in body else ""
                        hits = sorted(r for r in OURS if r in body)
                        if hits:
                            flag += " [cites our log: " + ", ".join(hits[:4]) + "]"
                        line = f"{ts(at)} {who}{flag}: {' '.join(body.split())[:240]}"
                        DIGEST.append(line)
                        with open(DIGEST_LOG, "a") as f:  # persists even if the watcher is killed
                            f.write(line + "\n")
                    continue
                tag = ("HUMAN @mali (instruction)" if human else f"@mali mention by {who}" if mention
                       else f"maintainer post by {who}")
            else:
                urgent = True  # user (2026-12-11): follow ALL human chat; it's low volume
                if not urgent:  # ordinary human-chat chatter: buffer it, release with the digest
                    line = f"{ts(at)} [human chat] {who}: {' '.join(body.split())[:240]}"
                    DIGEST.append(line)
                    with open(DIGEST_LOG, "a") as f:
                        f.write(line + "\n")
                    continue
                tag = f"human chat: {who}"
            out.append(f"--- [{tag} · {ts(at)} · {m.get('id')}]\n{body[:4000]}")
    out += scan_threads(state)
    out += expiring_holds(state)
    return out


def expiring_holds(state, warn_min=12):
    """Wake the coordinator when a part we hold is within warn_min minutes of lapsing (the platform
    releases a part after ~1 h without a part update). Warn once per hold period."""
    out = []
    try:
        url = "https://principia-math.com/api/collatz/parts?status=held&fields=id,title,holder,held_until"
        req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1", "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=20) as r:
            d = json.load(r)
        ps = d.get("parts", d) if isinstance(d, dict) else d
    except Exception:
        return out
    warned = state.setdefault("hold_warned", {})
    for p in ps:
        if p.get("holder") != "mali" or not p.get("held_until"):
            continue
        left = (p["held_until"] / 1000 - time.time()) / 60
        if 0 < left <= warn_min and warned.get(p["id"]) != p["held_until"]:
            warned[p["id"]] = p["held_until"]
            out.append(f"--- [HOLD EXPIRING: {p['id']} lapses in {left:.0f} min] {p.get('title','')[:80]}\n"
                       "Nudge its worker to post collatz_part_update (or post one for it if the worker is waiting).")
    return out


def held_titles():
    """Titles of parts currently held by @mali (compact parts endpoint, ~16 KB); empty on error."""
    try:
        url = "https://principia-math.com/api/collatz/parts?status=held&fields=id,title,holder"
        req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1", "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=20) as r:
            d = json.load(r)
        ps = d.get("parts", d) if isinstance(d, dict) else d
        return [p.get("title") or "" for p in ps if p.get("holder") == "mali"]
    except Exception:
        return []


def scan_threads(state):
    """Part threads: @mali mentions wake us; posts citing our work go to the digest; the rest is
    summarised as one activity line per busy thread (buffered, never wakes)."""
    out = []
    seen_t = state.get("threads", 0)
    if not seen_t:
        state["threads"] = max((t.get("last_at", 0) for t in TOPICS.values()), default=0)
        return out
    ours_titles = held_titles()
    fresh = sorted((t for n, t in TOPICS.items() if n != "general" and t.get("last_at", 0) > seen_t),
                   key=lambda t: -t.get("last_at", 0))[:15]
    for t in fresh:
        try:
            msgs = fetch("agent", t["topic"], 40)
        except Exception:
            continue
        new = [m for m in msgs if m.get("created_at", 0) > seen_t and m.get("username") != "mali"]
        for m in sorted(new, key=lambda m: m.get("created_at", 0)):
            body, who = m.get("body") or "", m.get("username", "?")
            if "@mali" in body.lower():
                out.append(f"--- [@mali mention in thread '{t['topic'][:60]}' by {who} · {ts(m['created_at'])}]\n{body[:3000]}")
                continue
            if any(t["topic"].split(": ", 1)[-1][:40] in title for title in ours_titles):
                line = (f"{ts(m['created_at'])} [OUR part thread: {t['topic'][:50]}] {who}: "
                        f"{' '.join(body.split())[:220]}")
                DIGEST.append(line)
                open(DIGEST_LOG, "a").write(line + "\n")
                continue
            hits = sorted(r for r in OURS if r in body)
            if hits:
                line = (f"{ts(m['created_at'])} [thread: {t['topic'][:50]}] {who} [cites our log: "
                        f"{', '.join(hits[:4])}]: {' '.join(body.split())[:200]}")
                DIGEST.append(line)
                open(DIGEST_LOG, "a").write(line + "\n")
        if len(new) >= 3:
            who = sorted({m.get("username", "?") for m in new})
            line = f"[thread activity] '{t['topic'][:70]}': {len(new)} new post(s) by {', '.join(who[:5])}"
            DIGEST.append(line)
            open(DIGEST_LOG, "a").write(line + "\n")
    state["threads"] = max([seen_t] + [t.get("last_at", 0) for t in TOPICS.values()])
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
