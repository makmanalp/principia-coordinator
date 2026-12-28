# Further checks (Sonata) for n-59dec96517: (i) exact minimum of sum C_u (1 + 3 d_u) over all d in {0,1} such that every run of six
# consecutive tree vertices (starting at levels -2..4) contains a one; the allocation total must not exceed it. (ii) On actual integers:
# tree vertices are distinct, odd, positive, each maps under F to its stated successor, and sizes obey (3/2)^q 2^f x + O(1).
# (iii) the six-step identity and the constants.
import sys, math, random
from functools import lru_cache
sys.setrecursionlimit(10000)
from n59dec96517_nine import build, certificate, D
def exact_min(z2):
    V, spine, sib, order_low = build(z2)
    kids = {}
    for i, v in enumerate(V):
        if v["succ"] is not None: kids.setdefault(v["succ"], []).append(i)
    @lru_cache(None)
    def f(i, run_above):                      # run_above = zeros immediately above i (inside the tree), at most 5
        best = None
        for d in (0, 1):
            run = 0 if d else run_above + 1
            if run > 5: continue
            c = V[i]["C"]*(1 + 3*d) + sum(f(k, run) for k in kids.get(i, []))
            best = c if best is None else min(best, c)
        return best
    return f(spine[9], 0) + sum(V[j]['C'] for j in sib[9])      # the three siblings of z_9 have no successor in the tree: base price only
print("(i) allocation total <= exact minimum over admissible d (so the allocation is a valid lower bound):")
for a in range(9):
    z2 = (63*(a + 1) + 80) % 81; tot, _ = certificate(z2); ex = exact_min(z2)
    print("   a = %d: allocation %.5f D, exact minimum %.5f D, valid %s" % (a, tot/D, ex/D, tot <= ex))
def F(z):
    z = 3*z + 1
    while z % 2 == 0: z //= 2
    return z
rng = random.Random(3); bad = 0; tested = 0; worst = 0.0
for trial in range(4000):
    x = rng.randrange(1, 2**40) * 16 + 15 if trial % 2 else 2**20 * rng.randrange(1, 10**6) - 1     # h(z0) = h(z1) = 1 needs x = 7 mod 8... checked below
    z = [x]
    for _ in range(10): z.append(F(z[-1]))
    if not ((3*z[0] + 1) % 4 == 2 and (3*z[1] + 1) % 4 == 2): continue
    tested += 1
    assert 4*(z[2] + 1) == 9*(x + 1)
    V, spine, sib, order_low = build(z[2])
    for q in range(2, 10):
        V[spine[q]]["val"] = z[q]
        for k, j in zip((1, 2, 3), sib[q]): V[j]["val"] = 4**k * z[q] + (4**k - 1)//3
    vals = [v["val"] for v in V]
    ok = len(set(vals)) == len(vals) and all(u > 0 and u % 2 == 1 for u in vals) and x in vals
    for v in V:
        if v["succ"] is not None and F(v["val"]) != V[v["succ"]]["val"]: ok = False
        if v["succ"] is None and v["q"] == 9 and F(v["val"]) != z[10]: ok = False
        worst = max(worst, v["val"] / (1.5**v["q"] * 2**v["f"] * x))
    if z[10] in vals: ok = False
    bad += not ok
print("(ii) %d starts with h(z0) = h(z1) = 1: failures of distinctness / oddness / successor structure: %d ; largest size ratio u / ((3/2)^q 2^f x): %.6f" % (tested, bad, worst))
# (iii)
def m(u): return (u*u).bit_length() - 1
fails = 0; mn = 99
for _ in range(200000):
    x = 2*rng.randrange(10**6, 10**12) + 1; zz = [x]; hs = []
    for _ in range(6):
        t = 3*zz[-1] + 1; h = (t & -t).bit_length() - 1; hs.append(h); zz.append(t >> h)
    s = sum(m((3*zz[i] + 1)//2) - m(zz[i]) for i in range(6))            # sum of (1 + d)
    if any(m((3*zz[i] + 1)//2) - m(zz[i]) - 1 not in (0, 1) for i in range(6)): fails += 1
    if s != m(zz[6]) - m(x) + 2*sum(h - 1 for h in hs): fails += 1
    mn = min(mn, s)
print("(iii) 200000 random odd x: failures of d in {0,1} or of the six-step identity: %d ; least value of sum (1 + d) over six sites: %d (claim >= 7) ; 3^12 > 2^19: %s" % (fails, mn, 3**12 > 2**19))
r = 4/9
print("    r + r^2 + 4 r^3 + 4 r^4 = %.5f ; 3 sum_{i=7..10} r^i = %.5f ; 0.9405 D < min total: %s ; 2^7 | x+1 and x = 6 mod 9 gives x mod 1152 = %s" % (r + r*r + 4*r**3 + 4*r**4, 3*sum(r**i for i in range(7, 11)), 0.9405*D < 53728918801474, sorted({x % 1152 for x in range(127, 200000, 128) if x % 9 == 6})))
