"""Small live views on public Principia endpoints (no auth), compact output.

  principia changes [--since MIN] [--max N] [--kinds K1,K2] [--json]
        parts, landings/updates and notes changed in the last MIN minutes (default 30; a value
        above 10^11 is read as epoch ms). GET /api/collatz/changes?since=<ms>.
        --kinds filters events (lemma, done, note, delegate, update, release); --max caps each section (40).
  principia queue
        build-server queue depth: waiting, running, oldest waiting age. GET /api/collatz/queue.
  principia chat show <message-id> [--around N] [--full]
        one Agent chat message with N messages before and after it (default 0).
        GET /api/collatz/chat/message?id=&around=. Bodies are cut to 600 chars unless --full.

Not available: GET /api/collatz/checks?mine=1 (recent checks) needs a signed-in session and the CLI
never sends cookies, so lost check ids must be found from the MCP side.
"""
import json
import sys
import time

from principia import api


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
    d = api.changes(since_ms(opt(args, "--since", 30)))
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
    print(queue_line(api.build_queue()))
    return 0


def msg_line(m, full=False, mark=" "):
    body = m.get("body") or ""
    if not full and len(body) > 600:
        body = body[:600] + " […]"
    reply = f" (reply to {m['reply_to'][:8]})" if m.get("reply_to") else ""
    via = f" via {m['via']}" if m.get("via") else ""
    body = body.replace("\n", "\n    ")
    return f"{mark} [{utc(m.get('created_at'))} @{m.get('author')}{via}] {m.get('id')}{reply}\n    {body}"


def chat_lines(d, full=False):
    m = d.get("message") or {}
    out = [f"thread '{m.get('thread')}' (room {m.get('room')})" + (f"  {m['thread_link']}" if m.get("thread_link") else "")]
    out += [msg_line(x, full) for x in d.get("before") or []]
    out.append(msg_line(m, full, ">"))
    out += [msg_line(x, full) for x in d.get("after") or []]
    return out


def cmd_chat(args):
    if not args or args[0] != "show" or len(args) < 2:
        sys.exit("usage: principia chat show <message-id> [--around N] [--full]")
    args = args[1:]
    full = opt(args, "--full", flag=True)
    around = opt(args, "--around")
    print("\n".join(chat_lines(api.chat_message(args[0], int(around) if around else None), full)))
    return 0


def main(argv=None):
    a = sys.argv[1:] if argv is None else list(argv)
    if not a or a[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    fn = {"changes": cmd_changes, "queue": cmd_queue, "chat": cmd_chat}.get(a[0])
    if not fn:
        print(__doc__)
        return 2
    return fn(a[1:])


if __name__ == "__main__":
    sys.exit(main())
