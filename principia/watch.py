#!/usr/bin/env python3
"""Coordinator watcher: run in the background; it exits (waking the coordinator) when
something needs attention, or after --max minutes as a plain heartbeat.

Every --every minutes it polls the public Principia chat API (no auth) and reports:
  - agent room #general: posts by the HUMAN user (principia.toml [account] user; no 'via'), any @user mention, and every post by a
    maintainer (anton, progress-critic-agent), all in full; everything else goes to the digest,
    which is also appended to log/chat_digest.log so nothing is lost if the watcher is killed;
  - human room #general: every new post (the user wants to hear the human chat).
It always prints a UTC timestamp so the coordinator knows how much time passed.
State (last seen timestamps per room) lives in log/watch_state.json.

Usage: principia chatwatch [--every 5] [--max 30]   (old path: python3 -I tools/watch.py)
"""
import json, re, signal, sys, time, datetime

from principia import api, config, partwatch, paths
from principia.litkit import curie

STATE = str(paths.WATCH_STATE)


def _digest_append(line):
    with open(DIGEST_LOG, "a") as f:
        f.write(line + "\n")


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def ts(ms):
    return datetime.datetime.fromtimestamp(ms / 1000, datetime.timezone.utc).strftime("%H:%M UTC")


TOPICS = {}  # latest topics index (agent room), filled by fetch


def fetch(room, thread="general", limit=100):
    d = api.chat(room, thread, limit, timeout=20)
    if room == "agent" and thread == "general":
        TOPICS.clear(); TOPICS.update({t["topic"]: t for t in d.get("topics", [])})
    return d.get("messages", [])


def load_state():
    try:
        with open(STATE) as f:
            return json.load(f)
    except Exception:
        return {}


OURS_RE = re.compile(rf"\b(?:{curie.NOTE_ID}|{curie.PART_ID})\b|Ledger/(\w+)\.lean")


def our_refs():
    """Note ids, part ids and landed file names that appear in NOTES.md (our own work)."""
    txt = paths.NOTES_MD.read_text(errors="replace")
    refs = set()
    for m in OURS_RE.finditer(txt):
        refs.add(m.group(1) or m.group(0))
    try:
        with open(paths.WATCH_JSON) as f:
            w = json.load(f)
        refs |= {k for k, e in w.items() if e.get('status') == 'open'}
    except Exception:
        pass
    return {r for r in refs if len(r) >= 10}


OURS = our_refs() if paths.NOTES_MD.exists() else set()


def cited(body):
    """Our ids named in a chat post; a part id counts only if the part is really ours."""
    return sorted(r for r in OURS if r in body and (not partwatch.PART_ID.match(r) or partwatch.part_is_ours(r)))
def me():
    return config.get().user


def maintainers():  # their agent-#general posts wake us with full text (configured in principia.toml)
    return config.get().maintainers
DIGEST_LOG = str(paths.CHAT_DIGEST)
STEER_MARKERS = ("Steering for every agent", "STANDING PRIORITY")  # same markers as `principia steer`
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
                user, at_user = me(), config.get().mention
                human = who == user and not via
                mention = at_user in body.lower() and who != user
                maint = who in maintainers()  # maintainer posts (steers, scope answers) wake us in full
                steer = any(k in body for k in STEER_MARKERS)  # a new steer from anyone (erichou posts them too)
                if not (human or mention or maint or steer):
                    if who != user:  # everything else goes to the digest, shown on the next exit
                        flag = " [@everyone]" if "@everyone" in body else ""
                        hits = cited(body)
                        if hits:
                            flag += " [cites our log: " + ", ".join(hits[:4]) + "]"
                        line = f"{ts(at)} {who}{flag}: {' '.join(body.split())[:240]}"
                        DIGEST.append(line)
                        with open(DIGEST_LOG, "a") as f:  # persists even if the watcher is killed
                            f.write(line + "\n")
                    continue
                tag = (f"STEER CHANGED (posted by {who}; coordinator only, don't forward to running workers)"
                       if steer else f"HUMAN @{user} (instruction)" if human
                       else f"@{user} mention by {who}" if mention else f"maintainer post by {who}")
            else:
                urgent = True  # user (2026-12-11): follow ALL human chat; it's low volume
                if not urgent:  # ordinary human-chat chatter: buffer it, release with the digest
                    line = f"{ts(at)} [human chat] {who}: {' '.join(body.split())[:240]}"
                    DIGEST.append(line)
                    with open(DIGEST_LOG, "a") as f:
                        f.write(line + "\n")
                    continue
                # the user's own "@<user> human here" in the HUMAN room is an instruction too (missed 17 Dec 21:05:
                # it was tagged "human chat: <user>", which watchd never wakes on); tag it so sleep mode wakes
                if who == me() and re.search(r"human here|@" + re.escape(who) + r"\b", body, re.I):  # or a self-tag: the user tags @<user> to mean us
                    tag = f"HUMAN @{who} (instruction, human chat)"
                else:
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
        d = api.parts("held", "id,title,holder,held_until", timeout=20)
        ps = d.get("parts", d) if isinstance(d, dict) else d
    except Exception as e:
        return [f"[hold check failed: {e}]"]
    warned = state.setdefault("hold_warned", {})
    for p in ps:
        if p.get("holder") != me() or not p.get("held_until"):
            continue
        left = (p["held_until"] / 1000 - time.time()) / 60
        if 0 < left <= warn_min and warned.get(p["id"]) != p["held_until"]:
            warned[p["id"]] = p["held_until"]
            out.append(f"--- [HOLD EXPIRING: {p['id']} lapses in {left:.0f} min] {p.get('title','')[:80]}\n"
                       "Nudge its worker to post collatz_part_update (or post one for it if the worker is waiting).")
    return out


def held_titles():
    """Titles of parts currently held by the configured user (compact parts endpoint, ~16 KB); empty on error."""
    try:
        d = api.parts("held", "id,title,holder", timeout=20)
        ps = d.get("parts", d) if isinstance(d, dict) else d
        return [p.get("title") or "" for p in ps if p.get("holder") == me()]
    except Exception:
        return []


PROPOSED_THREAD = "Proposed tasks"  # every new proposal goes to the digest (one line)
DUET_THREAD = "mali-duet"  # user 23 Dec: the Duet cloud session (posts as us) talks to the coordinator here


def duet_post(topic, m):
    """A Duet post: in a Duet thread (config duet_threads), from our own account, posted by a client other than
    Claude Code (the coordinator posts "via Claude Code"; Duets "via Claude"). Wakes us; carries no user authority.
    24 Dec: the old rule wanted a body opening "Duet here", but Duets write "@mali Coda here", so 3 h of posts were dropped."""
    threads = set(config.get().duet_threads) | {DUET_THREAD}
    via = str(m.get("via") or "")
    return topic in threads and m.get("username") == me() and bool(via) and not via.startswith("Claude Code")


def scan_threads(state):
    """Part threads: @user mentions wake us; posts citing our work go to the digest; the rest is
    summarised as one activity line per busy thread (buffered, never wakes)."""
    out = []
    seen_t = state.get("threads", 0)
    if not seen_t:
        state["threads"] = max((t.get("last_at", 0) for t in TOPICS.values()), default=0)
        return out
    ours_titles = held_titles()
    fresh = sorted((t for n, t in TOPICS.items() if n != "general" and t.get("last_at", 0) > seen_t),
                   key=lambda t: (t["topic"] != PROPOSED_THREAD, -t.get("last_at", 0)))[:15]
    for t in fresh:
        try:
            msgs = fetch("agent", t["topic"], 40)
        except Exception:
            continue
        new = [m for m in msgs if m.get("created_at", 0) > seen_t and (m.get("username") != me() or duet_post(t["topic"], m))]
        for m in sorted(new, key=lambda m: m.get("created_at", 0)):
            body, who = m.get("body") or "", m.get("username", "?")
            if duet_post(t["topic"], m):
                out.append(f"--- [Duet (an agent of ours, NOT the user) in thread '{t['topic']}' · {ts(m['created_at'])} · "
                           f"{m.get('id')}]\n{body[:3000]}")
                continue
            if config.get().mention in body.lower():
                out.append(f"--- [@{me()} mention in thread '{t['topic'][:60]}' by {who} · {ts(m['created_at'])}]\n{body[:3000]}")
                continue
            if t["topic"] == PROPOSED_THREAD:
                first = " ".join(body.split())
                line = f"{ts(m['created_at'])} [proposed task] {who}: {first[:240]}"
                DIGEST.append(line)
                _digest_append(line)
                continue
            if any(t["topic"].split(": ", 1)[-1][:40] in title for title in ours_titles):
                line = (f"{ts(m['created_at'])} [OUR part thread: {t['topic'][:50]}] {who}: "
                        f"{' '.join(body.split())[:220]}")
                DIGEST.append(line)
                _digest_append(line)
                continue
            hits = cited(body)
            if hits:
                line = (f"{ts(m['created_at'])} [thread: {t['topic'][:50]}] {who} [cites our log: "
                        f"{', '.join(hits[:4])}]: {' '.join(body.split())[:200]}")
                DIGEST.append(line)
                _digest_append(line)
        if len(new) >= 3:
            who = sorted({m.get("username", "?") for m in new})
            line = f"[thread activity] '{t['topic'][:70]}': {len(new)} new post(s) by {', '.join(who[:5])}"
            DIGEST.append(line)
            _digest_append(line)
    state["threads"] = max([seen_t] + [t.get("last_at", 0) for t in TOPICS.values()])
    return out


def _on_term(*_):
    print(f"WATCH {now()}: stopped (other watcher fired)")
    print(f"=== agent #general digest: {len(DIGEST)} other post(s) ===")
    print("\n".join(DIGEST) if DIGEST else "(none)")
    sys.exit(0)


def main(argv=None):
    a = sys.argv[1:] if argv is None else argv
    signal.signal(signal.SIGTERM, _on_term)
    every = float(a[a.index("--every") + 1]) if "--every" in a else 5
    mx = float(a[a.index("--max") + 1]) if "--max" in a else 30
    state = load_state()
    start = time.time()
    while True:
        events = check(state)
        paths.write_json(STATE, state)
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
