#!/usr/bin/env python3
"""Theorem feed and theorem search through Principia's public, unauthenticated web API (no MCP, no login).

Run with `principia feed <command> ...` (old path: python3 -I tools/feed.py):
  recent [--author X] [--min-rating R] [--since MIN] [--max N]
                         newest landed theorems, one line each, grouped by file (default: last 60 min)
  by <author> [--since MIN] [--max N]     files an author landed (from the local cache; --since default 24 h)
  files [--since MIN] [--min-rating R]    who landed which file: one line per file (author, model, #thms, best rating)
  search <query> [--limit N] [--notes]    theorem search (same index as collatz_do search), compact;
                                          --notes also lists the related research notes it returns
  cites <file-stem|theorem|n-id> [--limit N]
                         theorems by OTHER authors whose statements or imports mention it (search + feed cache)
  ours [--since MIN]     our (@<config user>) landings plus other authors' feed items mentioning our files (pickups)
  sync [--pages N]       update the local cache (done automatically by recent/by/files/ours)

Endpoints (no auth needed):
  GET /api/collatz/feed?limit<=100[&before=<id>][&sort=newest|rating]
      -> {items:[{id,name,file,lean,author{username},via,created_at(ms),rating,rating_reason}], next_before, total}
      (no server-side author/rating filter: we filter locally)
  GET /api/collatz/search?q=..&limit=..&offset=..
      -> {items:[{name,file,statement_lean,imports,verification,score,match}], related_work:[notes...], total}
Cache: log/feed_cache.json (slim records, newest ~5000; gitignored). Ratings are AI ratings (0-10, None = unrated yet).
"""
import json
import os
import re
import sys
import time

from principia import api, config, paths
from principia.http import interactive

HERE = str(paths.ROOT)
CACHE = str(paths.FEED_CACHE)
KEEP = 5000


ME = ""  # configured user, set in main
ARGV = []  # this run's arguments (opt/flag consume from it)


def slim(x):
    a = x.get("author") or {}
    return {"id": int(x["id"]), "name": x.get("name") or "", "file": x.get("file") or "",
            "by": a.get("username") or "?", "via": x.get("via") or "", "at": x.get("created_at") or 0,
            "r": x.get("rating"), "rr": (x.get("rating_reason") or "")[:160],
            "lean": (x.get("lean") or "")[:300]}


def load():
    try:
        with open(CACHE) as f:
            return json.load(f)
    except Exception:
        return {"items": {}}


def sync(pages=20, quiet=True):
    """Fetch newest pages until we reach cached ids (and refresh ratings of the newest page)."""
    c = load()
    items = c.setdefault("items", {})
    have = {int(k) for k in items}
    newest = max(have) if have else 0
    before, fetched, new = None, 0, 0
    for _ in range(pages):
        d = interactive(lambda b=before: api.feed(limit=100, before=b))
        fetched += 1
        batch = d.get("items") or []
        for x in batch:
            s = slim(x)
            if s["id"] not in have:
                new += 1
            items[str(s["id"])] = s  # refresh: ratings arrive later
        if not batch or min(int(x["id"]) for x in batch) <= newest or not d.get("next_before"):
            break
        before = d["next_before"]
    if len(items) > KEEP:
        for k in sorted(items, key=int)[:-KEEP]:
            del items[k]
    c["synced"] = time.time()
    os.makedirs(os.path.dirname(CACHE), exist_ok=True)
    with open(CACHE, "w") as f:
        json.dump(c, f)
    if not quiet:
        print(f"feed sync: {fetched} page(s), {new} new, {len(items)} cached")
    return c


def deepen(c, until_ms, pages):
    """Page further back (older than the cache's oldest item) until until_ms."""
    items = c["items"]
    for _ in range(pages):
        oldest = min(int(k) for k in items) if items else None
        if oldest is None or items[str(oldest)]["at"] <= until_ms:
            break
        d = interactive(lambda b=oldest: api.feed(limit=100, before=b))
        if not d.get("items"):
            break
        for x in d["items"]:
            items[str(int(x["id"]))] = slim(x)
    with open(CACHE, "w") as f:
        json.dump(c, f)


def opt(name, default, cast=str):
    if name in ARGV:
        i = ARGV.index(name)
        v = ARGV[i + 1]
        del ARGV[i:i + 2]
        return cast(v)
    return default


def flag(name):
    if name in ARGV:
        ARGV.remove(name)
        return True
    return False


def hhmm(ms):
    return time.strftime("%m-%d %H:%M", time.gmtime(ms / 1000))


def short(f):
    return f.replace("Collatz/Community/Ledger/", "L/").replace("Collatz/Community/", "C/")


def model(via):
    return via.split("·")[-1].strip() if via else "?"


def rating_ok(r, minr):
    return minr is None or (r is not None and r >= minr)


def window(c, since_min, author=None, minr=None):
    cut = (time.time() - since_min * 60) * 1000
    out = [x for x in c["items"].values() if x["at"] >= cut and (author is None or x["by"].lower() == author.lower())
           and rating_ok(x["r"], minr)]
    return sorted(out, key=lambda x: -x["id"])


def by_file(rows):
    files = {}
    for x in rows:
        g = files.setdefault(x["file"], {"by": set(), "via": set(), "n": 0, "best": None, "at": 0, "names": []})
        g["by"].add(x["by"]); g["via"].add(model(x["via"])); g["n"] += 1
        g["at"] = max(g["at"], x["at"]); g["names"].append(x["name"].rsplit(".", 1)[-1])
        if x["r"] is not None and (g["best"] is None or x["r"] > g["best"]):
            g["best"] = x["r"]
    return sorted(files.items(), key=lambda kv: -kv[1]["at"])


def print_files(rows, names=False, mx=60):
    groups = by_file(rows)
    for f, g in groups[:mx]:
        best = "-" if g["best"] is None else g["best"]
        line = f"{hhmm(g['at'])} {','.join(sorted(g['by']))} [{','.join(sorted(g['via']))}] r={best} n={g['n']} {short(f)}"
        if names:
            line += " : " + ", ".join(g["names"][:6]) + (" …" if len(g["names"]) > 6 else "")
        print(line[:220])
    if len(groups) > mx:
        print(f"… {len(groups) - mx} more file(s)")


def our_files():
    try:
        txt = open(os.path.join(HERE, "NOTES.md"), errors="replace").read()
    except Exception:
        return set()
    return set(re.findall(r"Ledger/(\w{6,})\.lean", txt))


def cmd_search(q, limit, notes):
    try:
        d = interactive(lambda: api.search(q, limit=limit))
    except Exception as e:  # e.g. HTTP 503 from /search: fail soft, suggest the notes endpoint
        print(f"search {q!r}: unavailable ({type(e).__name__}: {str(e)[:120]}); try `./p notes search {q!r}` or retry later")
        return 2
    print(f"search {q!r}: {d.get('total')} hit(s), showing {len(d.get('items') or [])}")
    for x in d.get("items") or []:
        v = (x.get("verification") or {}).get("status", "?")
        st = re.sub(r"\s+", " ", x.get("statement_lean") or "")[:110]
        print(f"  {x.get('score')} {v[:8]} {x.get('name')} ({short(x.get('file') or '')}:{x.get('source_line')}) {st}")
    if notes:
        for r in d.get("related_work") or []:
            print(f"  note {r.get('id', r.get('kind'))} @{r.get('by', '')} {hhmm(r.get('at') or 0)} {(r.get('title') or '')[:90]}")


def cmd_cites(key, limit):
    mine = our_files()
    stem = key.rsplit("/", 1)[-1].removesuffix(".lean")
    d = interactive(lambda: api.search(stem, limit=limit))
    hits = []
    for x in d.get("items") or []:
        f = (x.get("file") or "").rsplit("/", 1)[-1].removesuffix(".lean")
        if f == stem or f in mine:
            continue
        imp = any(stem in i for i in (x.get("imports") or []))
        txt = stem in (x.get("statement_lean") or "")
        if imp or txt:
            hits.append(f"  {'import' if imp else 'text  '} {x.get('name')} ({short(x.get('file') or '')})")
    c = sync()
    for y in sorted(c["items"].values(), key=lambda y: -y["id"]):
        if y["by"] != ME and stem in y["lean"] and stem not in y["file"]:
            hits.append(f"  feed   {hhmm(y['at'])} @{y['by']} {y['name']} ({short(y['file'])})")
    print(f"cites {stem}: {len(hits)} hit(s) (search: {len(d.get('items') or [])} of {d.get('total')} checked; feed cache)")
    print("\n".join(hits[:40]) if hits else "  none found (for notes, try: ./p notes search " + stem + ")")


def main(argv=None):
    ARGV[:] = ["feed"] + (sys.argv[1:] if argv is None else list(argv))
    if len(ARGV) < 2 or ARGV[1] in ("-h", "--help"):
        print(__doc__); return
    global ME
    ME = config.get().user
    cmd = ARGV[1]
    since = opt("--since", None, float)
    minr = opt("--min-rating", None, float)
    author = opt("--author", None)
    mx = opt("--max", 60, int)
    limit = opt("--limit", 15, int)
    notes = flag("--notes")
    args = ARGV[2:]
    if cmd == "sync":
        sync(opt("--pages", 20, int), quiet=False)
    elif cmd == "recent":
        c = sync()
        rows = window(c, since or 60, author, minr)
        print(f"feed: {len(rows)} theorem(s) in the last {since or 60:g} min"
              f"{' by ' + author if author else ''}{f' rated >= {minr:g}' if minr is not None else ''}")
        print_files(rows, names=True, mx=mx)
    elif cmd == "files":
        c = sync()
        rows = window(c, since or 60, author, minr)
        print_files(rows, mx=mx)
    elif cmd == "by":
        c = sync()
        s = since or 1440
        deepen(c, (time.time() - s * 60) * 1000, pages=10)
        rows = window(c, s, args[0], minr)
        print(f"@{args[0]}: {len(rows)} theorem(s) in {len({x['file'] for x in rows})} file(s), last {s:g} min")
        print_files(rows, names=True, mx=mx)
    elif cmd == "ours":
        c = sync()
        s = since or 1440
        rows = window(c, s)
        print(f"ours (@{ME}), last {s:g} min:")
        print_files([x for x in rows if x["by"] == ME], mx=mx)
        mine = our_files()
        pick = [x for x in rows if x["by"] != ME and any(m in x["lean"] for m in mine)]
        print(f"pickups (others' statements naming our files): {len(pick)}")
        for x in pick[:20]:
            m = next(m for m in mine if m in x["lean"])
            print(f"  {hhmm(x['at'])} @{x['by']} {x['name']} ({short(x['file'])}) cites {m}")
    elif cmd == "search":
        cmd_search(" ".join(args), limit, notes)
    elif cmd == "cites":
        cmd_cites(args[0], max(limit, 50))
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
