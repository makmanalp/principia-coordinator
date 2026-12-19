#!/usr/bin/env python3
"""Small extractors for oversized Principia tool outputs (the files they spill to).

Run with `principia pj <command> <file> [args]` (old path: python3 -I tools/pj.py). Print only what is needed.

  queue   <status.json>             build-server queue depth and state
  part    <next_step.json>          the assigned part, steer, discussion (no same_route)
  find    <n-id> [dir ...]          locate a note in spilled pages on disk (index: log/note_index.json), print it
  note    <notes_page.json> <n-id>  one note section, with base64 blocks elided
  archive <notes_page.json> <n-id> <outdir>
                                    decode the note's base64 block(s), print SHA-256, untar
  times   <notes_page.json>         channel and first/last note timestamps (to locate pages)

For an archive split across two notes, pass both ids joined by a comma: n-aaa,n-bbb
"""
import pathlib
import base64
import hashlib
import io
import json
import re
import sys
import os
import tarfile

from principia import config, paths


def unwrap(d):
    """Spills may be a list of MCP content blocks [{"type":"text","text":"<json>"}]."""
    while isinstance(d, list) and d and isinstance(d[0], dict) and "text" in d[0]:
        txt = "".join(b.get("text", "") for b in d if isinstance(b, dict))
        try:
            d = json.loads(txt)
        except Exception:
            return {"body": txt}
    return d


def load(path):
    with open(path) as f:
        return unwrap(json.load(f))


def section(body, nid):
    i = body.find(f'id="{nid}"')
    if i < 0:
        return None
    s = body.rfind("\n## ", 0, i)
    # end at the heading of the next note, not at a "##" inside this note's body
    nxt = body.find('id="n-', i + 20)
    e = -1 if nxt < 0 else body.rfind("\n## ", i, nxt)
    return body[s:(len(body) if e < 0 else e)]


B64 = re.compile(r"```(?:base64)?\n([A-Za-z0-9+/=\n]{400,})```")


def cmd_queue(path):
    b = load(path)["build_server"]
    print(json.dumps({k: b.get(k) for k in ("online", "paused", "busy", "checks")}))


def part_status(d):
    p = d["part"]
    st = (p.get("status") or "?").lower()
    steer = p.get("steer") or ""
    if not isinstance(steer, str):
        steer = json.dumps(steer)
    goal = p.get("goal") or ""
    flags = []
    if re.match(r"\W*lowered", steer, re.I):
        flags.append("LOWERED")
    if re.match(r"\W*paused", steer, re.I):
        flags.append("PAUSED")
    if re.search(r"sole owner|please claim|reserved for|designate @?\w+|for @\w+ to claim", goal + " " + steer, re.I):
        flags.append("RESERVED")
    if st == "open":
        s = "OPEN"
    elif st == "done":
        s = "DONE"
    else:
        s = f"HELD by {p.get('holder')}"
        if p.get("co_holders"):
            s += f" (+co {p.get('co_holders')})"
    return f"STATUS: {s} {'/'.join(flags)} kind={p.get('kind')}"


def brief(items):
    out = []
    for x in (items or [])[:10]:
        if isinstance(x, dict):
            out.append("  - " + " | ".join(str(x.get(k))[:110] for k in ("id", "kind", "by", "what", "title") if x.get(k)))
        else:
            out.append("  - " + str(x)[:120])
    return out


def cmd_part(path):
    d = load(path)
    print(part_status(d))
    p = d["part"]
    keep = ("id", "kind", "title", "goal", "lean_name", "lean_file", "steer", "status", "thread")
    print(json.dumps({k: p.get(k) for k in keep}, indent=1, ensure_ascii=False))
    for key in ("read_first", "earlier_work"):
        if d.get(key):
            print(f"--- {key} ({len(d[key])}, max 10 shown)")
            print("\n".join(brief(d[key])))
    print("--- discussion")
    for m in d.get("discussion", []):
        print(f"[{m.get('by')}] {m.get('text', '')[:1500]}")
    print("--- instructions (first 600 chars; full text is the steer)")
    print(d.get("instructions", "")[:600])


def page_body(path):
    txt = pathlib.Path(path).read_text(errors="replace")
    try:
        d = unwrap(json.loads(txt))
        return d["body"] if isinstance(d, dict) and "body" in d else (d if isinstance(d, str) else txt)
    except Exception:
        return txt


def cmd_note(path, nid):
    body = page_body(path)
    t = section(body, nid)
    if t is None:
        print(f"{nid} not on this page")
        sys.exit(1)
    t = B64.sub("[base64 elided]", t)
    # unfenced or oddly fenced archives: any long base64-looking run
    t = re.sub(r"[A-Za-z0-9+/=]{400,}(?:\s*[A-Za-z0-9+/=]{40,})*", "[base64-like run elided]", t)
    print(t)


NOTE_ID = re.compile(r'id=\\?"(n-[0-9a-f]{6,})\\?"')
def default_globs():
    base = str(paths.sessions())
    return [base + "/*/tool-results", base + "/*/subagents/*/tool-results"]


def cmd_find(nid, *dirs):
    import glob
    cache = str(paths.data_path("note_index"))
    dl = [os.path.expanduser(x) for x in dirs] or [p for g in default_globs() for p in glob.glob(os.path.expanduser(g))]
    try:
        idx = json.load(open(cache))
    except Exception:
        idx = {}
    files = idx.setdefault("_files", {})  # path -> mtime scanned
    notes = idx.setdefault("notes", {})   # id -> [path, mtime]

    def scan():
        for dd in dl:
            for fp in glob.glob(os.path.join(dd, "*")):
                try:
                    mt = os.path.getmtime(fp)
                except OSError:
                    continue
                if files.get(fp) == mt or not os.path.isfile(fp):
                    continue
                files[fp] = mt
                try:
                    txt = open(fp, errors="replace").read()
                except OSError:
                    continue
                for m in NOTE_ID.finditer(txt):
                    notes[m.group(1)] = [fp, mt]

    hit = notes.get(nid)
    if not hit or not os.path.exists(hit[0]):
        scan()
        hit = notes.get(nid)
        try:
            json.dump(idx, open(cache, "w"))
        except OSError:
            pass
    if not hit:
        print(f"NOT FOUND locally: run `./p note {nid}` (one request to the public note endpoint)")
        sys.exit(1)
    print(f"[from {hit[0]}]")
    cmd_note(hit[0], nid)


def cmd_archive(path, nids, outdir):
    body = load(path)["body"]
    blocks = []
    for nid in nids.split(","):
        t = section(body, nid)
        if t is None:
            print(f"{nid} not on this page")
            sys.exit(1)
        blocks += [m.group(1).replace("\n", "") for m in B64.finditer(t)]
    data = base64.b64decode("".join(blocks))
    print(len(data), "bytes, sha256", hashlib.sha256(data).hexdigest())
    try:
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as tar:
            tar.extractall(outdir, filter="data")
            for m in tar.getmembers():
                print(" ", m.name, m.size)
    except tarfile.ReadError:
        # not a tarball (e.g. a single .xz file): save the raw payload
        os.makedirs(outdir, exist_ok=True)
        out = os.path.join(outdir, "payload.bin")
        with open(out, "wb") as f:
            f.write(data)
        print("  not a tarball; saved", out)


def cmd_times(path):
    d = load(path)
    ts = re.findall(r"\*(20\d\d-\d\d-\d\d \d\d:\d\d) UTC", d["body"])
    print(d.get("channel"), ts[:1], ts[-1:])


def cmd_chat(path, statefile="log/chat_seen.txt"):
    """Print messages for us since the last run: the human (config user, no 'via'),
    and any message mentioning @user. Updates the last-seen timestamp."""
    import datetime, os
    d = load(path)
    msgs = d.get("messages", [])
    seen = 0
    if os.path.exists(statefile):
        seen = int(open(statefile).read().strip() or 0)
    newest = seen
    hits = 0
    for m in msgs:
        at = m.get("at", 0)
        newest = max(newest, at)
        if at <= seen:
            continue
        user = config.get().user
        human = m.get("by") == user and not m.get("via")
        mention = "@" + user in m.get("text", "") and m.get("by") != user
        if human or mention:
            hits += 1
            t = datetime.datetime.fromtimestamp(at / 1000, datetime.timezone.utc).strftime("%H:%M UTC")
            tag = f"HUMAN @{user}" if human else "mention by " + m.get("by", "?")
            print(f"[{tag} {t} {m.get('id')}]")
            print(m.get("text", "")[:3000])
            print("---")
    oldest = min((m.get("at", 0) for m in msgs), default=0)
    if seen and oldest > seen:
        print(f"WARNING: oldest message fetched is newer than last seen; raise the limit")  # noqa: F541
    open(statefile, "w").write(str(newest))
    print(f"{hits} message(s) for us; {len(msgs)} scanned")


CMDS = {"queue": cmd_queue, "part": cmd_part, "note": cmd_note,
        "archive": cmd_archive, "times": cmd_times,
        "chat": cmd_chat, "find": cmd_find}


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if len(argv) < 2 or argv[0] not in CMDS:
        print(__doc__)
        sys.exit(2)
    CMDS[argv[0]](*argv[1:])


if __name__ == "__main__":
    main()
