"""Coordinator pre-check before spawning a worker on a part: is it still open, unreserved,
not lowered/paused? Uses the public per-part endpoint (~1 KB each; no context cost), falling back
to the full parts list (~5.8 MB) on error.

usage: python3 -I tools/precheck.py <part-id> [<part-id> ...]
       python3 -I tools/precheck.py --show <part-id>   # read a part (goal, steer, sources, thread, holder,
                                                       # result, notes, checks) without collatz_next_step
       python3 -I tools/precheck.py --test             # per-part vs full list agree on one open/held part
"""
import gzip, json, re, sys, urllib.error, urllib.parse, urllib.request

SITE = "https://principia-math.com"


def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1", "Accept-Encoding": "gzip"})
    with urllib.request.urlopen(req, timeout=60) as r:
        raw = r.read()
        return json.loads(gzip.decompress(raw) if r.headers.get("Content-Encoding") == "gzip" else raw)


def fetch_parts(ids):
    """{id: part or None}; None = unknown part (404)."""
    try:
        out = {}
        for pid in ids:
            try:
                out[pid] = get(f"{SITE}/api/collatz/part?id={urllib.parse.quote(pid)}")
            except urllib.error.HTTPError as e:
                if e.code != 404:
                    raise
                out[pid] = None
        return out
    except Exception as e:
        print(f"(per-part endpoint failed: {e}; using the full list)")
        d = get(f"{SITE}/api/collatz/parts")
        parts = {p["id"]: p for p in d.get("parts", d)}
        return {pid: parts.get(pid) for pid in ids}


def show(pid):
    p = fetch_parts([pid])[pid]
    if not p:
        print(f"{pid}: UNKNOWN"); return
    print(f"{pid} [{p.get('status')}{' by ' + p['holder'] + ' via ' + str(p.get('held_via')) if p.get('holder') else ''}]"
          f" {p.get('kind')}/{p.get('work_type')} route={p.get('route')} pos={p.get('position')}")
    print(f"title: {p.get('title')}")
    for k in ("goal", "steer", "result", "lean_name", "lean_file"):
        if p.get(k):
            print(f"{k}: {p[k]}")
    for s in p.get("sources") or []:
        print(f"source: {s.get('title')} {SITE}{s.get('href', '')}" if str(s.get('href', '')).startswith('/') else f"source: {s}")
    print(f"thread: {p.get('thread')}  {SITE}{p.get('chat') or ''}")
    for k in ("co_holders", "notes", "checks"):
        if p.get(k):
            print(f"{k}: {json.dumps(p[k], ensure_ascii=False)[:600]}")


def selftest():
    d = get(f"{SITE}/api/collatz/parts?status=open,held&fields=id,status,holder")
    pid = d["parts"][0]["id"]
    one = fetch_parts([pid])[pid]
    ok = one and one["status"] == d["parts"][0]["status"] and one.get("holder") == d["parts"][0].get("holder")
    print(f"precheck --test: {pid} per-part {one and one['status']} vs list {d['parts'][0]['status']}: {'OK' if ok else 'MISMATCH'}")
    return bool(ok)


def main():
    if "--test" in sys.argv:
        sys.exit(0 if selftest() else 1)
    if "--show" in sys.argv:
        for pid in [a for a in sys.argv[1:] if a != "--show"]:
            show(pid)
        return
    parts = fetch_parts(sys.argv[1:])
    for pid in sys.argv[1:]:
        p = parts.get(pid)
        if not p:
            print(f"{pid}: UNKNOWN"); continue
        st, goal, steer = p.get("status"), (p.get("goal") or "").lower(), (p.get("steer") or "").lower()
        flag = "LOWERED" if re.match(r"\s*(critic[^:]*:\s*)?lowered\b", steer) else "PAUSED" if re.match(r"\s*(critic[^:]*:\s*)?(paused|retired)\b", steer) else ""
        if re.search(r"sole owner|please claim|reserved for|designate @?\w+|for @\w+ to claim", goal):
            flag = (flag + " RESERVED").strip()
        if p.get("work_type") and p.get("work_type") != "constructive":
            flag = (flag + f" WORKTYPE={p.get('work_type')}").strip()
        print(f"{pid}: {st.upper()}{' by '+p['holder'] if p.get('holder') else ''} {flag} | {p.get('kind')} | {p.get('title','')[:80]}")


if __name__ == "__main__":
    main()
