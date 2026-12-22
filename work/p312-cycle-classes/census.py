"""Invariants of the d<3000 census cycles (data: Dingus172's list of (d, xmin); words regenerated here)."""
from __future__ import annotations
import sys, math, collections
from cycles import cycle_from, invariants, pattern_size

rows = []
for line in open(sys.argv[1]):
    p = line.split()
    d, x = int(p[0]), int(p[1])
    c = cycle_from(x, d)
    assert c is not None and c[0] == x, (d, x)
    inv = invariants(c, d)
    assert inv["lam_err"] < 1e-9
    assert abs(inv["lam"]) < inv["runbound"]  # paper inequality, d>0
    rows.append(inv)
print("cycles", len(rows), "worlds", len({r['d'] for r in rows}))
ms = [r["m"] for r in rows]
print("m: max", max(ms), "mean %.2f" % (sum(ms)/len(ms)))
hist = collections.Counter(min(m, 40) // 5 * 5 for m in ms)
print("m histogram (bins of 5, 40=40+):", sorted(hist.items()))
# nontrivial: y >= 1 (cycle above d)
big = [r for r in rows if r["y"] >= 1]
print("cycles with y>=1:", len(big))
for lo, hi in [(1, 3), (3, 10), (10, 30), (30, 100), (100, 1e9)]:
    sel = [r for r in big if lo <= r["y"] < hi]
    if sel:
        print(f" y in [{lo},{hi}): n={len(sel)} m min/med/max = {min(r['m'] for r in sel)}/{sorted(r['m'] for r in sel)[len(sel)//2]}/{max(r['m'] for r in sel)}  S med {sorted(r['S'] for r in sel)[len(sel)//2]}  m/S med {sorted(r['m']/r['S'] for r in sel)[len(sel)//2]:.3f}")
# slack of m > y*Lam  and mass
sl = sorted(r["m"] / (r["y"] * r["lam"]) for r in big)
print("m/(y*Lam) over y>=1: min %.2f med %.2f" % (sl[0], sl[len(sl)//2]))
ms3 = sorted(3 * r["y"] * r["lam"] / r["mass"] for r in big)
print("3*y*Lam/mass over y>=1: min %.4f max %.4f" % (ms3[0], ms3[-1]))
# pattern sizes for S<=200
pp = [(r["S"], r["m"], pattern_size(r["w"], 1), pattern_size(r["w"], 3)) for r in big if r["S"] <= 200]
print("pattern sizes (S<=200, y>=1): n", len(pp))
for lo, hi in [(1, 20), (20, 50), (50, 100), (100, 201)]:
    sel = [p for p in pp if lo <= p[0] < hi]
    if sel:
        print(f" S in [{lo},{hi}): n={len(sel)} pat1/S med {sorted(p[2]/p[0] for p in sel)[len(sel)//2]:.3f} pat3/S med {sorted(p[3]/p[0] for p in sel)[len(sel)//2]:.3f} min pat3 {min(p[3] for p in sel)}")
# top worlds by max m
best = collections.defaultdict(int)
for r in rows: best[r["d"]] = max(best[r["d"]], r["m"])
top = sorted(best.items(), key=lambda t: -t[1])[:8]
print("worlds with largest m:", top)
# largest-m cycle with y>=10
cand = max((r for r in rows if r["y"] >= 10), key=lambda r: r["m"])
print("largest m with y>=10:", {k: cand[k] for k in ("d","xmin","y","S","K","m")})
