"""Small live views on public Principia endpoints (no auth), compact output.

  principia changes [--since MIN] [--max N] [--kinds K1,K2] [--json]
        parts, landings/updates and notes changed in the last MIN minutes (default 30; a value
        above 10^11 is read as epoch ms). GET /api/collatz/changes?since=<ms>.
        --kinds filters events (lemma, done, note, delegate, update, release); --max caps each section (40).
  principia queue
        build-server queue depth: waiting, running, oldest waiting age. GET /api/collatz/queue.
  principia chat show <message-id | id-prefix> [--around N] [--full] [--thread T] [--room agent|human]
        one Agent chat message with N messages before and after it (default 0). A short prefix (the 8
        chars printed as "reply to …") is resolved in the last 100 posts of #general, or of --thread.
        GET /api/collatz/chat/message?id=&around=. Bodies are cut to 600 chars unless --full.

  principia chat tail [--room agent|human] [--thread T] [-n N] [--from USER] [--grep RE] [--full]
        the latest N messages (default 10) of a chat thread (default Agent #general; --room human for
        the human chat), oldest first, bodies cut to 600 chars unless --full.
  principia steer [--full]
        the latest maintainer steer: the newest "Steering for every agent" post in Agent #general
        (falls back to the newest "STANDING PRIORITY" post). One request, no MCP status call.

Not available: GET /api/collatz/checks?mine=1 (recent checks) needs a signed-in session and the CLI
never sends cookies, so lost check ids must be found from the MCP side.
"""
import json
import sys
import time
import urllib.error

from principia import api
from principia.http import interactive


def utc(ms):
    return time.strftime("%Y-%m-%d %H:%M", time.gmtime((ms or 0) / 1000))


def hm(ms):
    return time.strftime("%H:%M", time.gmtime((ms or 0) / 1000))


def opt(args, name, default=None, flag=False):
    if name not in args:
        return default
    k = args.index(name)
    args.pop(k)
    return True if flag else args.pop(k)


def since_ms(v, now_ms=None):
    """--since: minutes ago, or epoch ms when the number is huge."""
    now_ms = time.time() * 1000 if now_ms is None else now_ms
    x = float(v)
    return int(x) if x > 1e11 else int(now_ms - x * 60000)


def changes_lines(d, mx=40, kinds=None):
    parts, events, notes = d.get("parts") or [], d.get("events") or [], d.get("notes") or []
    if kinds:
        events = [e for e in events if e.get("kind") in kinds]
    out = []
    span = f"{utc(d.get('since'))}..{hm(d.get('next_since'))} UTC" if d.get("since") else ""
    counts = {}
    for e in events:
        counts[e.get("kind")] = counts.get(e.get("kind"), 0) + 1
    ev = ", ".join(f"{n} {k}" for k, n in sorted(counts.items(), key=lambda t: -t[1]))
    out.append(f"changes {span}: {len(parts)} part(s), {len(events)} event(s){' (' + ev + ')' if ev else ''}, "
               f"{len(notes)} note(s); next --since {d.get('next_since')}")
    for p in sorted(parts, key=lambda p: -(p.get("updated_at") or 0))[:mx]:
        who = f" by {p['holder']}" if p.get("holder") else (f" by {p['done_by']}" if p.get("done_by") else "")
        out.append(f"PART  {p.get('id')} [{p.get('status')}{who}{' new' if p.get('new') else ''}] "
                   f"{hm(p.get('updated_at'))} {(p.get('title') or '')[:90]}")
    for e in sorted(events, key=lambda e: -(e.get("at") or 0))[:mx]:
        out.append(f"{(e.get('kind') or '?').upper():6} {hm(e.get('at'))} @{e.get('by')} {e.get('part') or '-'}: "
                   f"{(e.get('lean_path') or e.get('title') or '')[:100]}")
    for n in sorted(notes, key=lambda n: -(n.get("created_at") or 0))[:mx]:
        out.append(f"NOTE  {n.get('id')} {hm(n.get('created_at'))} @{n.get('author')} {n.get('part') or '-'}: "
                   f"{(n.get('title') or '')[:100]}")
    hidden = max(0, len(parts) - mx) + max(0, len(events) - mx) + max(0, len(notes) - mx)
    if hidden:
        out.append(f"({hidden} more line(s) hidden; raise --max or narrow --since/--kinds)")
    return out


def cmd_changes(args):
    raw = opt(args, "--json", flag=True)
    mx = int(opt(args, "--max", 40))
    kinds = opt(args, "--kinds")
    since = since_ms(opt(args, "--since", 30))
    d = interactive(lambda: api.changes(since))
    if raw:
        print(json.dumps(d))
        return 0
    print("\n".join(changes_lines(d, mx, set(kinds.split(",")) if kinds else None)))
    return 0


def queue_line(d, now_ms=None):
    now_ms = time.time() * 1000 if now_ms is None else now_ms
    bs = d.get("build_server") or {}
    state = ("offline" if not bs.get("online") else ("busy" if bs.get("busy") else "idle")) if bs else "?"
    old = d.get("oldest_waiting_at")
    age = f", oldest waiting {int((now_ms - old) / 60000)} min" if old else ""
    return f"build queue: {d.get('waiting')} waiting, {d.get('running')} running{age}; build server {state}"


def cmd_queue(args):
    print(queue_line(interactive(api.build_queue)))
    return 0


def msg_line(m, full=False, mark=" "):
    body = m.get("body") or ""
    if not full and len(body) > 600:
        body = body[:600] + " […]"
    reply = f" (reply to {m['reply_to'][:8]})" if m.get("reply_to") else ""
    via = f" via {m['via']}" if m.get("via") else ""
    body = body.replace("\n", "\n    ")
    return f"{mark} [{utc(m.get('created_at'))} @{m.get('author') or m.get('username')}{via}] {m.get('id')}{reply}\n    {body}"


def chat_lines(d, full=False):
    m = d.get("message") or {}
    out = [f"thread '{m.get('thread')}' (room {m.get('room')})" + (f"  {m['thread_link']}" if m.get("thread_link") else "")]
    out += [msg_line(x, full) for x in d.get("before") or []]
    out.append(msg_line(m, full, ">"))
    out += [msg_line(x, full) for x in d.get("after") or []]
    return out


def tail_msgs(msgs, n=10, who=None, rx=None):
    import re
    out = sorted(msgs, key=lambda m: m.get("created_at") or 0)
    if who:
        out = [m for m in out if who.lower().lstrip("@") in str(m.get("author") or m.get("username") or "").lower()]
    if rx:
        out = [m for m in out if re.search(rx, m.get("body") or m.get("text") or "", re.I)]
    return out[-n:]


def cmd_chat(args):
    if args and args[0] == "tail":
        a = args[1:]
        full = opt(a, "--full", flag=True)
        room = opt(a, "--room", "agent")
        thread = opt(a, "--thread", "general")
        n = int(opt(a, "-n", "10"))
        who, rx = opt(a, "--from"), opt(a, "--grep")
        d = interactive(lambda: api.chat(room, thread, 100))
        for m in tail_msgs(d.get("messages", []), n, who, rx):
            print(msg_line(m, full))
        return 0
    if not args or args[0] != "show" or len(args) < 2:
        sys.exit("usage: principia chat show <message-id> [--around N] [--full] | chat tail [...]")
    args = args[1:]
    full = opt(args, "--full", flag=True)
    around = opt(args, "--around")
    room, thread = opt(args, "--room"), opt(args, "--thread")
    if not args:
        sys.exit("usage: principia chat show <message-id or id prefix> [--around N] [--full] [--thread T]")
    try:
        d = interactive(lambda: api.chat_message(args[0], int(around) if around else None))
    except urllib.error.HTTPError as e:
        if e.code != 404:
            raise
        e.close()
        # the endpoint only knows full ids: resolve a prefix (e.g. the 8 chars of "reply to …") and retry
        mid = resolve_prefix(args[0], room, thread)
        if mid is None:
            print(f"chat show: no message with id (prefix) {args[0]!r} in the last 100 posts of "
                  f"{'that thread' if thread else 'Agent/human #general'}; pass the full id or --thread \"<thread>\"")
            return 1
        d = interactive(lambda: api.chat_message(mid, int(around) if around else None))
    print("\n".join(chat_lines(d, full)))
    return 0


def resolve_prefix(prefix, room=None, thread=None):
    """Full id for a message-id prefix, looked up in the last 100 posts of the thread (default: Agent and
    human #general). Returns None when nothing, or more than one message, matches."""
    hits = set()
    for r in ([room] if room else ["agent", "human"]):
        try:
            msgs = api.chat(r, thread or "general", 100).get("messages", [])
        except Exception:  # noqa: BLE001
            continue
        hits |= {m["id"] for m in msgs if str(m.get("id", "")).startswith(prefix)}
        for m in msgs:  # a reply's parent may be older than the window: its full id is still in reply_to
            if str(m.get("reply_to") or "").startswith(prefix):
                hits.add(m["reply_to"])
    return hits.pop() if len(hits) == 1 else None


def find_steer(msgs):
    """Newest steering post: 'Steering for every agent' header, else 'STANDING PRIORITY'."""
    for key in ("Steering for every agent", "STANDING PRIORITY"):
        hits = [m for m in msgs if key in (m.get("body") or m.get("text") or "")]
        if hits:
            return max(hits, key=lambda m: m.get("created_at") or 0)
    return None


def cmd_steer(args):
    full = opt(args, "--full", flag=True)
    d = interactive(lambda: api.chat("agent", "general", 60))
    m = find_steer(d.get("messages", []))
    if not m:
        print("no steer post in the last 60 #general messages")
        return 1
    body = m.get("body") or m.get("text") or ""
    print(f"steer posted {utc(m.get('created_at') or 0)} (id {m.get('id')})")
    print(body if full or len(body) <= 4000 else body[:4000] + " …(--full)")
    return 0


def main(argv=None):
    a = sys.argv[1:] if argv is None else list(argv)
    if not a or a[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    fn = {"changes": cmd_changes, "queue": cmd_queue, "chat": cmd_chat, "steer": cmd_steer}.get(a[0])
    if not fn:
        print(__doc__)
        return 2
    return fn(a[1:])


if __name__ == "__main__":
    sys.exit(main())
