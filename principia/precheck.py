"""Coordinator pre-check before spawning a worker on a part: is it still open, unreserved,
not lowered/paused? Uses the public per-part endpoint (~1 KB each; no context cost), falling back
to the full parts list (~5.8 MB) on error.

usage: principia parts precheck <part-id> [<part-id> ...] [--related]   (--related: also search notes on title tokens)     (old path: python3 -I tools/precheck.py)
       principia parts show <part-id>    # = precheck --show: read a part (goal, steer, sources, thread, holder,
                                         # result, notes, checks) without collatz_next_step
       principia parts test              # per-part vs full list agree on one open/held part (+ partwatch --test)
"""
import json, re, sys, urllib.error

from principia import api
from principia.http import Budget, interactive



def fetch_parts(ids):
    """{id: part or None}; None = unknown part (404)."""
    try:
        out = {}
        budget = Budget()
        for pid in ids:
            try:
                out[pid] = interactive(lambda pid=pid: api.part(pid), budget)
            except urllib.error.HTTPError as e:
                if e.code != 404:
                    raise
                e.close()
                out[pid] = None
        return out
    except Exception as e:
        print(f"(per-part endpoint failed: {e}; using the full list)")
        d = interactive(api.parts, budget)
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
        print(f"source: {s.get('title')} {api.site()}{s.get('href', '')}" if str(s.get('href', '')).startswith('/') else f"source: {s}")
    print(f"thread: {p.get('thread')}  {api.site()}{p.get('chat') or ''}")
    for k in ("co_holders", "notes", "checks"):
        if p.get(k):
            print(f"{k}: {json.dumps(p[k], ensure_ascii=False)[:600]}")


def title_tokens(title, k=3):
    """Distinctive tokens: identifiers (CamelCase, b59049_36992, snake_case) first, then the longest words."""
    ids = re.findall(r"\b[a-z]?\d+_\d+\b|\b(?:[A-Z][a-z0-9]+){2,}\w*|\b\w+_\w+\b", title)
    words = sorted({w for w in re.findall(r"[A-Za-z]{7,}", title)}, key=lambda w: -len(w))
    out = []
    for t in ids + words:
        if t not in out and not any(t in o for o in out):
            out.append(t)
    return out[:k]


def show_related(title):
    toks = title_tokens(title)
    if not toks:
        print("  related: (no distinctive tokens in the title)"); return
    seen = {}
    try:
        for t in toks:
            for n in (api.notes_search(t, limit=8) or {}).get("notes") or []:
                seen.setdefault(n.get("id"), n)
    except Exception as e:
        print(f"  related: search failed ({type(e).__name__}: {str(e)[:100]})"); return
    print(f"  related notes for {', '.join(toks)}: {len(seen)} hit(s)")
    for n in list(seen.values())[:8]:
        print(f"    {n.get('id')} @{n.get('author')} {(n.get('title') or '')[:90]}")


def selftest():
    d = api.parts("open,held", "id,status,holder")
    pid = d["parts"][0]["id"]
    one = fetch_parts([pid])[pid]
    ok = one and one["status"] == d["parts"][0]["status"] and one.get("holder") == d["parts"][0].get("holder")
    print(f"precheck --test: {pid} per-part {one and one['status']} vs list {d['parts'][0]['status']}: {'OK' if ok else 'MISMATCH'}")
    return bool(ok)


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if "--test" in argv:
        sys.exit(0 if selftest() else 1)
    if "--show" in argv:
        for pid in [a for a in argv if a != "--show"]:
            show(pid)
        return
    related = "--related" in argv
    argv = [a for a in argv if a != "--related"]
    parts = fetch_parts(argv)
    for pid in argv:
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
        if related:
            show_related(p.get("title") or "")


if __name__ == "__main__":
    main()
