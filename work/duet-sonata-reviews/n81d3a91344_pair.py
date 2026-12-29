# Own replay (Sonata) of item 1 of Anton's note n-81d3a91344 (supplement G). Exact integers.
# Claim: every positive m = 21539124 mod 3^16 meets a smaller positive start. For odd m the helpers are
#   y = (33554432 m - 20227905)/43046721,  z = (524288 m - 174897)/531441,
# reaching 128 m + 89 and 16 m + 17 in 18 and 15 shortcuts. "It suffices to have a positive visitor below m meeting either 128m+89
# or 256m+179, and one meeting either 16m+17 or 32m+35."
import random, sys
from collections import Counter
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x
MOD = 3**16; RES = 21539124
assert 43046721 == 3**16 and 531441 == 3**12 and 33554432 == 2**25 and 524288 == 2**19
rng = random.Random(12); bad = 0; n = 0
meet = Counter(); worst = 0; rows = []
for trial in range(4000):
    m = RES + MOD * rng.getrandbits(rng.choice((8, 40, 120)))
    if m % 2 == 0: continue                       # an even m meets its own half
    n += 1
    y, ry = divmod(2**25 * m - 20227905, 3**16); z, rz = divmod(2**19 * m - 174897, 3**12)
    ok = ry == 0 and rz == 0 and 0 < y < m and 0 < z < m and Tn(y, 18) == 128*m + 89 and Tn(z, 15) == 16*m + 17
    bad += not ok
    # first date i at which the orbit of m lies on the orbit of y or of z (within 400 steps of each), and the stopping time of m
    oy = {}; x = y
    for k in range(600): oy.setdefault(x, k); x = T(x)
    oz = {}; x = z
    for k in range(600): oz.setdefault(x, k); x = T(x)
    x = m; found = None; sigma = None
    for i in range(500):
        if found is None and (x in oy or x in oz): found = (i, "y" if x in oy else "z", (oy.get(x) if x in oy else oz.get(x)) - i)
        if sigma is None and x < m: sigma = i
        if found is not None and sigma is not None: break
        x = T(x)
    gaps = []; x = m; g = 0
    for _ in range(12):
        g += 1; x = T(x)
        if x % 2 == 1: gaps.append(g); g = 0
    if found is None: meet["none in 500 steps"] += 1
    else:
        meet[(found[1], found[2])] += 1; worst = max(worst, found[0])
        rows.append((found[0], sigma, found[1], tuple(gaps[:2])))
print("odd members tested: %d ; failures of integrality, y < m, z < m, T^18 y = 128m+89, T^15 z = 16m+17: %d" % (n, bad))
print("m/y = %.4f, m/z = %.4f" % (3**16/2**25, 3**12/2**19))
print("first meeting of the orbit of m with the orbit of y or z: (helper, clock difference) counts:", sorted(meet.items(), key=lambda t: -t[1])[:8])
print("largest meeting date i: %d ; meetings at a date before m's own stopping time: %d of %d" % (worst, sum(1 for r in rows if r[1] is None or r[0] < r[1]), len(rows)))
byg = Counter((r[3], r[2]) for r in rows)
print("by the first two gaps of m (gap = distance between consecutive odd inputs) and helper:", sorted(byg.items(), key=lambda t: -t[1])[:10])
