#!/usr/bin/env python3 -I
"""Pandoro71 (#147): fetch compact metadata for the knowledge graph (public API, paced, cached in work/kg/raw/).
  parts.json  - all parts (compact fields), paginated
  notes.json  - all research notes (id,title,channel,author,via,part,created_at,chars,snippet) via /api/collatz/notes
Rerun with --refresh to refetch."""
import json, os, sys, time, urllib.request
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))  # repo root (the stage links principia/)
from principia.litkit import net  # noqa: E402
API = "https://principia-math.com/api/collatz"
RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "raw")
os.makedirs(RAW, exist_ok=True)
UA = {"User-Agent": "principia-cli (knowledge-graph build)", "Accept-Encoding": "identity"}


def get(url):
    for i in range(4):
        try:
            with net.urlopen(urllib.request.Request(url, headers=UA), timeout=90) as r:
                return json.load(r)
        except Exception as e:
            print("retry", url, e, file=sys.stderr)
            time.sleep(5 * (i + 1))
    raise SystemExit("failed " + url)


def paginate(base, key, limit):
    out, off = [], 0
    while True:
        d = get(f"{base}{'&' if '?' in base else '?'}limit={limit}&offset={off}")
        out += d[key]
        nxt = d.get("next_offset")
        print(key, len(out), file=sys.stderr)
        if not nxt or not d[key] or nxt == off:
            return out
        off = nxt
        time.sleep(0.6)


def main():
    ref = "--refresh" in sys.argv
    p = os.path.join(RAW, "parts.json")
    if ref or not os.path.exists(p):
        f = "id,status,title,route,kind,work_type,holder,done_by,done_via,done_at,created_at,updated_at,thread,chat,lean_file,sources,goal"
        json.dump(paginate(f"{API}/parts?fields={f}", "parts", 2000), open(p, "w"))
    n = os.path.join(RAW, "notes.json")
    if ref or not os.path.exists(n):
        json.dump(paginate(f"{API}/notes?q=", "notes", 100), open(n, "w"))


main()
