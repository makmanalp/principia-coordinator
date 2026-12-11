"""Wait (in the background) for a Lean check or landing, then exit with one line.
Replaces repeated sleep + check_status polling: one wake-up instead of many.

usage:
  python3 -I tools/waitland.py --check <check-id> [--max-min 45]   # preferred: sees failures too
  python3 -I tools/waitland.py <Collatz/Community/Ledger/Name.lean> [--max-min 45]
  python3 -I tools/waitland.py --check <check-id> --wake 270     # cache-warm mode (workers): exits after
      270 s with "WAITING <id>" if not finished; rerun it. A wake-up every 270 s keeps your prompt cache
      warm (~$0.05 per wake) instead of paying a ~$0.5 cache rewrite after a long silent wait.
Run it with run_in_background. With --check it polls the public check API
(https://principia-math.com/api/collatz/check?id=<id>, no MCP call) and prints
DONE ok=… landed=… or FAILED with the first lines of the verdict, or TIMEOUT.
With a path it only sees successful landings (files API).
"""
import json, sys, time, urllib.request

FILES = "https://principia-math.com/api/collatz/files"
CHECK = "https://principia-math.com/api/collatz/check?id="


def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": "curl/8.7.1"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def files():
    d = get(FILES)
    return {f["path"]: f for f in d.get("files", d)}


def wait_check(cid, mx):
    start = time.time()
    while time.time() - start < mx * 60:
        try:
            d = get(CHECK + cid)
        except Exception:
            time.sleep(60)
            continue
        if d.get("status") == "done":
            mins = int((time.time() - start) / 60)
            if d.get("ok"):
                print(f"DONE {cid} ok=True landed={d.get('landed')} path={d.get('path')} after {mins} min")
            else:
                v = str(d.get("verdict", ""))
                import re
                errs = [m.group(0) for m in re.finditer(r"[^\n'\"]{0,80}error[^\n'\"]{0,300}", v, re.I)]
                body = "\n".join(errs[:8]) if errs else v[:1500]
                print(f"FAILED {cid} landed={d.get('landed')} path={d.get('path')} after {mins} min\n{body}")
            return
        if WAKE and time.time() - start + 60 > WAKE:
            print(f"WAITING {cid}: not finished yet after {int(time.time()-start)} s; rerun waitland --check {cid} --wake {WAKE}"
                  + (f" --part {PART}" if PART else ""))
            hold_note()
            return
        time.sleep(60)
    print(f"TIMEOUT {cid}: not finished after {mx:.0f} min")


def wait_path(path, mx):
    try:
        before = files().get(path, {}).get("updated_at", 0)
    except Exception:
        before = 0
    start = time.time()
    while time.time() - start < mx * 60:
        time.sleep(60)
        try:
            f = files().get(path)
        except Exception:
            continue
        if f and f.get("updated_at", 0) > before:
            print(f"LANDED {path} sha={f.get('sha','')[:12]} sorries={f.get('sorries')} after {int((time.time()-start)/60)} min")
            return
    print(f"TIMEOUT {path}: not landed after {mx:.0f} min; use --check <id> to see failures")


WAKE = 0
PART = ""


def hold_note():
    """With --part <id>: warn when our hold on the part lapses within 20 min (platform releases after ~1 h
    of silence), so the worker posts a short collatz_part_update while it waits."""
    if not PART:
        return
    try:
        d = get("https://principia-math.com/api/collatz/part?id=" + PART)
        p = d.get("part", d)
        hu = p.get("held_until")
        if hu:
            left = (hu / 1000 - time.time()) / 60
            if left <= 20:
                print(f"UPDATE DUE: hold on {PART} lapses in {left:.0f} min. Post a short collatz_part_update "
                      "(Goal/Did/Result/Next: e.g. 'waiting on check <id>') now.")
    except Exception:
        pass


def main():
    global WAKE, PART
    a = sys.argv[1:]
    WAKE = int(a[a.index("--wake") + 1]) if "--wake" in a else 0
    PART = a[a.index("--part") + 1] if "--part" in a else ""
    if not a:
        sys.exit(__doc__)
    mx = float(a[a.index("--max-min") + 1]) if "--max-min" in a else 45
    if "--check" in a:
        wait_check(a[a.index("--check") + 1], mx)
    else:
        wait_path(a[0], mx)


if __name__ == "__main__":
    main()
