#!/usr/bin/env python3
"""Fetch Principia research notes through the public, unauthenticated web API (no MCP, no login).

Run with `principia notes <command> ...` (or `principia note <n-id>`; old path: python3 -I tools/notefetch.py):
  channels [--match RE]            list page slugs with size and updated_at (newest first)
  page <slug> [--out FILE]         save one page body (markdown) to FILE (default: the cache) and print its size
  note <n-id> [--cited-by] [--chat] [--full] [--scan] [--channel RE] [--max-pages N] [--refresh]
                                   print only that note's section (channel, author, time first). One request to
                                   GET /api/collatz/note?id= (no page scan); falls back to the cached page scan
                                   on any error (--scan forces it; --channel/--max-pages/--refresh apply there).
                                   --cited-by lists notes citing it; --chat lists agent-chat posts (14 days) citing it
  search <q> [--author A] [--channel C] [--part P] [--since T] [--cites n-...] [--limit N] [--offset K]
                                   server-side note search (GET /api/collatz/notes): id, title, snippet.
                                   <q> may be "" when another filter is given
  grep <regex> [--channel RE] [--max N]
                                   search cached pages; prints note id, slug and the matching line
  top [--n 30] [--since DAYS] [--author X] [--channel C] [--raw] [--json] [--write]
                                   most-cited notes: swarm-resistant PageRank over the cached notes, age-adjusted
                                   (a listing, not a filter; --write also writes work/kg/top_notes.json)
  scan [--channel RE] [--max-pages N]
                                   prefetch pages newest-first into the cache (indexes their note ids)

Endpoints (no auth needed):
  GET /api/collatz/note?id=n-...[&chat=1]          -> one note, its page, cited_by (notes; chat posts with chat=1)
  GET /api/collatz/notes?q=&author=&channel=&part=&since=&cites=  -> {"notes": [{id,title,snippet,...}], "next_offset"}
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
import urllib.error

from principia import api, paths

CACHE = str(paths.data_path("notes_cache", quiet=True))
INDEX = os.path.join(CACHE, "index.json")
CHANNELS = os.path.join(CACHE, "channels.json")
CHANNELS_TTL = 300  # seconds
ANCHOR = re.compile(r'<a id="(n-[0-9a-f]{6,})"></a>')
META = re.compile(r'\*(\d{4}-\d\d-\d\d \d\d:\d\d UTC) · @(\S+)(.*?)\*')
B64 = re.compile(r"```(?:base64)?\n([A-Za-z0-9+/=\n]{400,})```")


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
    ch = api.notes_channels()["channels"]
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
    d = api.notes_page(slug)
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
    print(t if full else elide(t))
    print(NO_ERRATA_LINE)
    return True


def elide(t):
    t = B64.sub("[base64 elided]", t)
    return re.sub(r"[A-Za-z0-9+/=]{400,}(?:\s*[A-Za-z0-9+/=]{40,})*", "[base64-like run elided]", t)


NO_ERRATA_LINE = "(errata not available from the public API; use collatz_get_note for corrections)"


def errata_text(d: dict) -> str:
    """Errata/addenda of a /api/collatz/note answer, oldest first, as '--- Erratum (...) ---' blocks."""
    items = [e for e in (d.get("errata") or []) if isinstance(e, dict)]
    items.sort(key=lambda e: e.get("at") or 0)
    return "".join(
        f"\n\n--- Erratum ({utc(e.get('at'))}, by {e.get('by')} via {e.get('via') or '?'}) ---\n"
        f"{(e.get('text') or '').rstrip()}"
        for e in items
    )


def note_text(d, full=False):
    """Render a /api/collatz/note answer like a page section: same header line as print_note."""
    nid, when = d.get("id"), (utc(d.get("created_at")) + " UTC") if d.get("created_at") else ""
    via = f" via {d['via']}" if d.get("via") else ""
    head = f"[{nid}] channel={d.get('page') or d.get('channel')}"
    if when:
        head += f" time={when} author=@{d.get('author')}{via}"
    n_err = len([e for e in (d.get("errata") or []) if isinstance(e, dict)])
    if n_err:
        head += f" errata={n_err}"
    meta = f"*{when} · @{d.get('author')}{via}*"
    body = (d.get("body") or "").rstrip()
    t = f"## {d.get('title') or ''}\n\n<a id=\"{nid}\"></a>{meta}\n\n{body}"
    t = (t if full else elide(t)) + errata_text(d)
    if "errata" not in d:
        t += "\n\n" + NO_ERRATA_LINE
    return head + "\n" + t


def cited_lines(d, notes=True, chat=True):
    out = []
    for c in d.get("cited_by") or []:
        k = c.get("kind")
        if k == "note" and notes:
            out.append(f"  note {c.get('id')} {utc(c.get('created_at'))} @{c.get('author')}: {(c.get('title') or '')[:110]}")
        elif k == "chat" and chat:
            out.append(f"  chat {c.get('id')} {utc(c.get('created_at'))} @{c.get('author')} in "
                       f"'{(c.get('thread') or '')[:60]}'")
    return out


def note_via_api(nid, full=False, cited=False, chat=False):
    """Print the note from GET /api/collatz/note. Returns False (print nothing) on any error."""
    try:
        d = api.note(nid, chat=chat)
        if not isinstance(d, dict) or d.get("id") != nid or "body" not in d:
            return False
    except Exception:  # noqa: BLE001  (404, network, old server): fall back to the page scan
        return False
    print(note_text(d, full))
    if cited or chat:
        lines = cited_lines(d, notes=cited, chat=chat)
        what = " and ".join(w for w, on in (("notes", cited), ("chat posts", chat)) if on)
        print(f"\n--- cited by ({len(lines)} {what})")
        print("\n".join(lines) if lines else "  (none)")
    if d.get("page"):  # keep the local id index warm for grep/fallback lookups
        try:
            idx = load_index()
            if idx["notes"].get(nid) != d["page"]:
                idx["notes"][nid] = d["page"]
                save_index(idx)
        except Exception:  # noqa: BLE001
            pass
    try:  # write-through to the prior side cache (files only; the index picks them up on the next `prior`)
        body = cached_body(d["page"]) if d.get("page") else None
        if not (body and f'<a id="{nid}"></a>' in body):
            from principia import internal_prior
            internal_prior.save_single(CACHE, d)
    except Exception:  # noqa: BLE001
        pass
    return True


def cmd_note(args):
    cited = opt(args, "--cited-by", flag=True)
    chat = opt(args, "--chat", flag=True)
    force_scan = opt(args, "--scan", flag=True)
    chm = opt(args, "--channel")
    cap = int(opt(args, "--max-pages", 40))
    refresh = opt(args, "--refresh", flag=True)
    full = opt(args, "--full", flag=True)
    nid = args[0]
    if not nid.startswith("n-"):
        nid = "n-" + nid
    if not force_scan and note_via_api(nid, full, cited, chat):
        return
    if cited or chat:
        print("(note endpoint unavailable: --cited-by/--chat need it; showing the note from the page scan)",
              file=sys.stderr)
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


BACKOFF = (30, 60, 120)  # seconds between tries when the server is overloaded (D1 HTTP 500s)
MAX_RETRY_AFTER = 600


def with_backoff(fn, sleep=time.sleep):
    """fn(), retried after 30/60/120 s (or the server's Retry-After) on HTTP 429/5xx; the last error propagates."""
    for delay in (*BACKOFF, None):
        try:
            return fn()
        except urllib.error.HTTPError as e:
            if delay is None or not (e.code == 429 or e.code >= 500):
                raise
            after = (e.headers.get("Retry-After") or "") if e.headers else ""
            if after.strip().isdigit():
                delay = min(int(after), MAX_RETRY_AFTER)
            print(f"HTTP {e.code}; retrying in {delay} s", file=sys.stderr)
            sleep(delay)


def cmd_scan(args, sleep=time.sleep):
    chm = opt(args, "--channel")
    cap = int(opt(args, "--max-pages", 40))
    idx = load_index()
    n = 0
    try:
        for c in scan_order(with_backoff(channels, sleep)):
            if chm and not re.search(chm, c["slug"]):
                continue
            if not stale(c, idx):
                continue
            if n >= cap:
                break
            with_backoff(lambda c=c: fetch_page(c["slug"], idx, page_key(c)), sleep)
            n += 1
            if n % 10 == 0:
                save_index(idx)
    finally:
        save_index(idx)  # keep what was fetched even when the server stays down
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
    print(staleness_line())


STAMP = re.compile(r"\*(\d{4}-\d\d-\d\d \d\d:\d\d) UTC · @")


def newest_cached(cache=None):
    """Newest note timestamp ('YYYY-MM-DD HH:MM', UTC) in the cached pages, or None."""
    import glob
    best = None
    for f in glob.glob(os.path.join(cache or CACHE, "*.md")):
        try:
            with open(f, encoding="utf-8", errors="replace") as fh:
                ds = STAMP.findall(fh.read())
        except OSError:
            continue
        if ds and (best is None or max(ds) > best):
            best = max(ds)
    return best


def staleness_line(newest=None, cache=None, limit=50, fetch=None):
    """One line: 'index current to <time>; N newer notes on the server' (one cheap request), or
    '... server not checked' when it cannot be reached. newest: 'YYYY-MM-DD HH:MM' UTC (default: newest cached note)."""
    import calendar
    newest = newest or newest_cached(cache)
    if not newest:
        return "index current to: (no cached notes); server not checked"
    ms = int(calendar.timegm(time.strptime(newest, "%Y-%m-%d %H:%M")) * 1000) + 60000  # minute resolution
    try:
        d = (fetch or api.notes_search)(None, since=ms, limit=limit, timeout=8)
    except Exception:  # noqa: BLE001
        return f"index current to {newest} UTC; server not checked"
    n = len(d.get("notes") or [])
    return f"index current to {newest} UTC; {n}{'+' if n >= limit else ''} newer notes on the server"


def search_lines(d):
    out = []
    for n in d.get("notes") or []:
        part = f" part={n['part']}" if n.get("part") else ""
        out.append(f"{n.get('id')}\t{utc(n.get('created_at'))}\t@{n.get('author')}\t{n.get('page') or n.get('channel')}"
                   f"{part}\t{(n.get('title') or '')[:120]}")
        sn = " ".join((n.get("snippet") or "").split())
        if sn:
            out.append(f"    {sn[:240]}")
    return out


def cmd_search(args):
    kw = {k: opt(args, "--" + k) for k in ("author", "channel", "part", "since", "cites", "limit", "offset")}
    query = args[0] if args else None
    if not query and not any(kw.values()):
        sys.exit("usage: principia notes search <q> [--author A] [--channel C] [--part P] [--since T] "
                 "[--cites n-...] [--limit N] [--offset K]")
    if kw["author"]:
        kw["author"] = kw["author"].lstrip("@")
    d = api.notes_search(query or None, **kw)
    lines = search_lines(d)
    print("\n".join(lines) if lines else "(no notes)")
    n = len(d.get("notes") or [])
    more = f"; more with --offset {d['next_offset']}" if d.get("next_offset") else ""
    print(f"({n} note(s){more}; read one with: principia note <n-id>)")


def cmd_top(args):
    from principia import notetop
    notetop.main(args)


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    if len(argv) < 1 or argv[0] in ("-h", "--help"):
        print(__doc__)
        return
    cmd, args = argv[0], argv[1:]
    fn = {"channels": cmd_channels, "page": cmd_page, "note": cmd_note,
          "grep": cmd_grep, "scan": cmd_scan, "search": cmd_search, "top": cmd_top}.get(cmd)
    if not fn:
        print(__doc__)
        sys.exit(2)
    fn(args)


if __name__ == "__main__":
    main()
