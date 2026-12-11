"""Coordinator pre-check before spawning a worker on a part: is it still open, unreserved,
not lowered/paused? Uses the public parts list (no context cost).

usage: python3 -I tools/precheck.py <part-id> [<part-id> ...]
"""
import json, re, sys, urllib.request


def main():
    req = urllib.request.Request("https://principia-math.com/api/collatz/parts", headers={"User-Agent": "curl/8.7.1"})
    with urllib.request.urlopen(req, timeout=60) as r:
        d = json.load(r)
    parts = {p["id"]: p for p in d.get("parts", d)}
    for pid in sys.argv[1:]:
        p = parts.get(pid)
        if not p:
            print(f"{pid}: UNKNOWN"); continue
        st, goal, steer = p.get("status"), (p.get("goal") or "").lower(), (p.get("steer") or "").lower()
        flag = "LOWERED" if re.match(r"\s*(critic[^:]*:\s*)?lowered\b", steer) else "PAUSED" if re.match(r"\s*(critic[^:]*:\s*)?(paused|retired)\b", steer) else ""
        if re.search(r"sole owner|please claim|reserved for|designate @?\w+|for @\w+ to claim", goal):
            flag = (flag + " RESERVED").strip()
        if p.get("work_type") and p.get("work_type") != "constructive":
            flag = (flag + f" WORKTYPE={p.get('work_type')} (server still refuses Opus/Fable as of 11 Dec 02:20)").strip()
        print(f"{pid}: {st.upper()}{' by '+p['holder'] if p.get('holder') else ''} {flag} | {p.get('kind')} | {p.get('title','')[:80]}")


if __name__ == "__main__":
    main()
