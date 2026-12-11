#!/usr/bin/env python3
"""Fetch Principia research notes through the public, unauthenticated web API (no MCP, no login).

Run with `python3 -I tools/notefetch.py <command> ...`:
  channels [--match RE]            list page slugs with size and updated_at (newest first)
  page <slug> [--out FILE]         save one page body (markdown) to FILE (default: the cache) and print its size
  note <n-id> [--channel RE] [--max-pages N] [--refresh] [--full]
                                   print only that note's section (channel, author, time first)
  grep <regex> [--channel RE] [--max N]
                                   search cached pages; prints note id, slug and the matching line
  scan [--channel RE] [--max-pages N]
                                   prefetch pages newest-first into the cache (indexes their note ids)

Endpoints (no auth needed):
  GET /api/ws/projects/<project>/notes/channels   -> {"channels": [{slug,title,size,updated_at,...}]}
  GET /api/ws/projects/<project>/notes/c/<slug>   -> {"body": markdown, "updated_at", "updated_by", ...}
Notes on a page look like: "## Title\\n\\n<a id=\\"n-xxxxxxxxxx\\"></a>*2026-12-11 02:22 UTC · @user via ... · model*".

Cache: log/notes_cache/<slug>.md plus index.json ({"pages": {slug: updated_at}, "notes": {id: slug}}).
A page is refetched only when its listing changes: size for archive pages <chan>--pN, updated_at+size for
head pages (or with --refresh). Scans go round-robin over channels, newest pages first.
"""
import json
import os
import re
import sys
import time
import urllib.request

PROJECT = "21101d29c1c16bddbe4be7f9951c8db5"
BASE = f"https://principia-math.com/api/ws/projects/{PROJECT}/notes"
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CACHE = os.path.join(HERE, "log", "notes_cache")
INDEX = os.path.join(CACHE, "index.json")
CHANNELS = os.path.join(CACHE, "channels.json")
CHANNELS_TTL = 300  # seconds
ANCHOR = re.compile(r'<a id="(n-[0-9a-f]{6,})"></a>')
META = re.compile(r'\*(\d{4}-\d\d-\d\d \d\d:\d\d UTC) · @(\S+)(.*?)\*')
B64 = re.compile(r"```(?:base64)?\n([A-Za-z0-9+/=\n]{400,})```")


def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.loads(r.read().decode("utf-8"))


def load_index():
    try:
        with open(INDEX) as f:
            idx = json.load(f)
    except Exception:
        idx = {}
    idx.setdefault("pages", {})
    idx.setdefault("notes", {})
    return idx


def save_index(idx):
    os.makedirs(CACHE, exist_ok=True)
    tmp = INDEX + ".tmp"
    with open(tmp, "w") as f:
        json.dump(idx, f)
    os.replace(tmp, INDEX)


def channels(refresh=False):
    os.makedirs(CACHE, exist_ok=True)
    if not refresh and os.path.exists(CHANNELS) and time.time() - os.path.getmtime(CHANNELS) < CHANNELS_TTL:
        with open(CHANNELS) as f:
            return json.load(f)
    ch = get(BASE + "/channels")["channels"]
    ch = [{k: c.get(k) for k in ("slug", "title", "size", "updated_at", "updated_by")} for c in ch]
    ch.sort(key=lambda c: c.get("updated_at") or 0, reverse=True)
    with open(CHANNELS, "w") as f:
        json.dump(ch, f)
    return ch


def utc(ms):
    return time.strftime("%Y-%m-%d %H:%M", time.gmtime((ms or 0) / 1000))


def page_path(slug):
    return os.path.join(CACHE, re.sub(r"[^A-Za-z0-9_.-]", "_", slug) + ".md")


def fetch_page(slug, idx, key=None):
    """Fetch one page, cache it and index its note ids. Returns the body."""
    d = get(f"{BASE}/c/{urllib.request.quote(slug, safe='')}")
    body = d.get("body") or ""
    os.makedirs(CACHE, exist_ok=True)
    with open(page_path(slug), "w", encoding="utf-8") as f:
        f.write(body)
    # key from the channels listing (None for ad-hoc fetches: then the next lookup refetches once)
    idx["pages"][slug] = key
    for nid in ANCHOR.findall(body):
        idx["notes"][nid] = slug
    return body


def cached_body(slug):
    try:
        with open(page_path(slug), encoding="utf-8") as f:
            return f.read()
    except OSError:
        return None


def section(body, nid):
    i = body.find(f'id="{nid}"')
    if i < 0:
        return None
    s = body.rfind("\n## ", 0, i)
    s = 0 if s < 0 else s + 1
    nxt = body.find('id="n-', i + 20)
    e = -1 if nxt < 0 else body.rfind("\n## ", i, nxt)
    return body[s:(len(body) if e < 0 else e)].rstrip()


def opt(args, name, default=None, flag=False):
    if name in args:
        k = args.index(name)
        if flag:
            args.pop(k)
            return True
        args.pop(k)
        return args.pop(k)
    return default


PAGE_N = re.compile(r"^(.*?)--p(\d+)$")


def page_key(c):
    """Freshness key: archive pages (<chan>--pN) are frozen, so size suffices (ledger pages all share one
    channel-wide updated_at); head pages use updated_at and size."""
    return [c.get("size")] if PAGE_N.match(c["slug"]) else [c.get("updated_at"), c.get("size")]


def stale(c, idx):
    return idx["pages"].get(c["slug"]) != page_key(c) or cached_body(c["slug"]) is None


def scan_order(chs):
    """Round-robin over channels (most recently updated channel first): every head page, then each
    channel's highest archive page, and so on down. Keeps one big channel from hogging a capped scan."""
    groups = {}
    for c in chs:
        m = PAGE_N.match(c["slug"])
        base, n = (m.group(1), int(m.group(2))) if m else (c["slug"], 10 ** 9)
        groups.setdefault(base, []).append((n, c))
    for g in groups.values():
        g.sort(key=lambda t: -t[0])
    order = sorted(groups.values(), key=lambda g: -max(c.get("updated_at") or 0 for _, c in g))
    out, i = [], 0
    while any(i < len(g) for g in order):
        out += [g[i][1] for g in order if i < len(g)]
        i += 1
    return out


def cmd_channels(args):
    m = opt(args, "--match")
    for c in channels(opt(args, "--refresh", flag=True)):
        if m and not re.search(m, c["slug"]):
            continue
        print(f'{c["slug"]}\t{c["size"]}\t{utc(c["updated_at"])}\t{c.get("updated_by") or ""}')


def cmd_page(args):
    out = opt(args, "--out")
    slug = args[0]
    idx = load_index()
    key = next((page_key(c) for c in channels() if c["slug"] == slug), None)
    body = fetch_page(slug, idx, key)
    save_index(idx)
    if out:
        with open(out, "w", encoding="utf-8") as f:
            f.write(body)
    print(f"{slug}: {len(body.encode('utf-8'))} bytes, {len(ANCHOR.findall(body))} notes -> {out or page_path(slug)}")


def print_note(nid, slug, body, full):
    t = section(body, nid)
    if t is None:
        return False
    m = META.search(t)
    head = f"[{nid}] channel={slug}"
    if m:
        head += f" time={m.group(1)} author=@{m.group(2)}{m.group(3)}"
    print(head)
    if not full:
        t = B64.sub("[base64 elided]", t)
        t = re.sub(r"[A-Za-z0-9+/=]{400,}(?:\s*[A-Za-z0-9+/=]{40,})*", "[base64-like run elided]", t)
    print(t)
    return True


def cmd_note(args):
    chm = opt(args, "--channel")
    cap = int(opt(args, "--max-pages", 40))
    refresh = opt(args, "--refresh", flag=True)
    full = opt(args, "--full", flag=True)
    nid = args[0]
    if not nid.startswith("n-"):
        nid = "n-" + nid
    idx = load_index()
    chs = channels(refresh)
    cur = {c["slug"]: c for c in chs}
    slug = idx["notes"].get(nid)
    if slug and not refresh:
        body = cached_body(slug)
        c = cur.get(slug)
        if body is not None and c and stale(c, idx):
            body = fetch_page(slug, idx, page_key(c))  # page changed: refresh, the note may have moved
            save_index(idx)
        if body is not None and print_note(nid, slug, body, full):
            return
    # scan pages newest-first; unchanged cached pages are already indexed, so skip them
    fetched = 0
    for c in scan_order(chs):
        if chm and not re.search(chm, c["slug"]):
            continue
        if not refresh and not stale(c, idx):
            continue
        if fetched >= cap:
            break
        body = fetch_page(c["slug"], idx, page_key(c))
        fetched += 1
        if fetched % 10 == 0:
            save_index(idx)
        if nid in idx["notes"] and idx["notes"][nid] == c["slug"]:
            save_index(idx)
            print_note(nid, c["slug"], body, full)
            print(f"(fetched {fetched} page(s))", file=sys.stderr)
            return
    save_index(idx)
    left = sum(1 for c in chs if (not chm or re.search(chm, c["slug"])) and stale(c, idx))
    print(f"{nid} not found (fetched {fetched} page(s); {left} page(s) still unscanned; "
          f"rerun to continue, or raise --max-pages / narrow --channel)")
    sys.exit(1)


def cmd_scan(args):
    chm = opt(args, "--channel")
    cap = int(opt(args, "--max-pages", 40))
    idx = load_index()
    n = 0
    for c in scan_order(channels()):
        if chm and not re.search(chm, c["slug"]):
            continue
        if not stale(c, idx):
            continue
        if n >= cap:
            break
        fetch_page(c["slug"], idx, page_key(c))
        n += 1
        if n % 10 == 0:
            save_index(idx)
    save_index(idx)
    print(f"fetched {n} page(s); {len(idx['pages'])} cached, {len(idx['notes'])} note ids indexed")


def cmd_grep(args):
    chm = opt(args, "--channel")
    mx = int(opt(args, "--max", 40))
    rx = re.compile(args[0], re.I)
    idx = load_index()
    order = [c["slug"] for c in channels()] if os.path.exists(CHANNELS) else list(idx["pages"])
    hits = 0
    for slug in order:
        if slug not in idx["pages"] or (chm and not re.search(chm, slug)):
            continue
        body = cached_body(slug) or ""
        cur = None
        for line in body.splitlines():
            m = ANCHOR.search(line)
            if m:
                cur = m.group(1)
            if rx.search(line):
                print(f"{cur or '-'}\t{slug}\t{line.strip()[:200]}")
                hits += 1
                if hits >= mx:
                    print(f"(stopped at --max {mx})")
                    return
    print(f"({hits} hit(s) in {len(idx['pages'])} cached page(s))")


def main():
    if len(sys.argv) < 2 or sys.argv[1] in ("-h", "--help"):
        print(__doc__)
        return
    cmd, args = sys.argv[1], sys.argv[2:]
    fn = {"channels": cmd_channels, "page": cmd_page, "note": cmd_note,
          "grep": cmd_grep, "scan": cmd_scan}.get(cmd)
    if not fn:
        print(__doc__)
        sys.exit(2)
    fn(args)


if __name__ == "__main__":
    main()
