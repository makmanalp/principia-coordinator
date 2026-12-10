"""Wait (in the background) until a Lean file lands in the ledger, then exit with one line.
Replaces repeated sleep + check_status polling: one wake-up instead of many.

usage: python3 -I tools/waitland.py <Collatz/Community/Ledger/Name.lean> [--max-min 45]
Run it with run_in_background. On exit it prints LANDED (sha, sorries) or TIMEOUT; on TIMEOUT
call collatz_do check_status once to see whether the check failed.
"""
import json, sys, time, urllib.request

API = "https://principia-math.com/api/collatz/files"


def files():
    req = urllib.request.Request(API, headers={"User-Agent": "curl/8.7.1"})
    with urllib.request.urlopen(req, timeout=60) as r:
        d = json.load(r)
    return {f["path"]: f for f in d.get("files", d)}


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    path = sys.argv[1]
    mx = float(sys.argv[sys.argv.index("--max-min") + 1]) if "--max-min" in sys.argv else 45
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
    print(f"TIMEOUT {path}: not landed after {mx:.0f} min; run collatz_do check_status once to see why")


if __name__ == "__main__":
    main()
