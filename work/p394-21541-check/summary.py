"""Summary table for the review (imports replay.py from this folder by path)."""
from __future__ import annotations
import math, random, runpy, sys
m = runpy.run_path(sys.argv[1], run_name="lib")
Cyc, find_cycles, cycle_from_word, report = m["Cyc"], m["find_cycles"], m["cycle_from_word"], m["report"]
rows = []
for q, c in [(3, -1), (3, 5), (3, 7), (3, 13), (3, -13), (3, 23), (3, 47), (3, 101), (3, 233), (3, 269), (3, -139), (5, 1), (5, 3)]:
    for xs in find_cycles(q, c, 4000 if q == 3 else 400):
        if len(xs) >= 2:
            rows.append((f"{q}x{c:+d}", report(f"{q}x{c:+d}", Cyc(q, c, xs))))
a = math.log2(3)
for K in (13, 21, 29, 39, 41, 53):
    for S in range(math.floor(K*a)+1, math.floor(K*a)+3):
        if math.gcd(K, S) == 1:
            times = [(i*S)//K for i in range(K)]
            cc, g, xs = cycle_from_word(times, S)
            rows.append(("mech", report(f"mech K{K} S{S}", Cyc(3, cc, xs), do_signed=S <= 90)))
for lab, r in rows:
    if r["two"] and (lab in ("3x-1", "5x+1", "mech") or r["ro"][0] is not True):
        print(r["label"], "K", r["K"], "S", r["S"], "m", r["m"] if r["m"] < 10**9 else f"2^{r['m'].bit_length()}",
              "maxcopy", r["maxcopy"], "log2(6m+1)", round(math.log2(6*r["m"]+1), 1), "z0", r["z0"], "zpm", r.get("zpm"),
              "rank_order", r["ro"][0])
two = [r for _, r in rows if r["two"]]
print("integer+mech cycles", len(rows), "two-level", len(two), "maxcopy<=log2(6m+1) all two-level:",
      all(2**r["maxcopy"] <= 6*r["m"]+1 for r in two))
