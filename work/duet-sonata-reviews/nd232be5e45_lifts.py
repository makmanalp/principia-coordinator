# Structural test (Sonata) for bullet 1 of supplement E at large q. A target Z + a, Z = 9^q u, is reached FOR EVERY large u by a
# start of the form 2^L 3^(2q-r) u + b <= m = 8^q u - 5 exactly when some signed integer b reaches a under T in L steps with r <= 2q
# odd steps and 2^L 3^(2q-r) < 8^q (or = 8^q with b <= -5). These are the "short paths with at most k' odd decisions" of p. 3-4.
# Enumerate all b with |b| <= BMAX forward. Compare with the exact all-depth sets found for q = 5..8 (reached for every u, |a| <= 64).
import math, sys
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1) // 2
WIN = int(sys.argv[1]); BMAX = int(sys.argv[2]); QMAX = int(sys.argv[3])
l3 = math.log2(3)
best = {}                        # a -> list of (r, L, b) Pareto: for each r the least L
for b in list(range(-BMAX, 0)) + list(range(1, BMAX + 1)):
    x = b; r = L = 0
    while L < 3*QMAX + 2 and r <= 2*QMAX:          # no cycle cut-off: the signed periods are needed
        if 0 < abs(x) <= WIN:
            d = best.setdefault(x, {})
            if r not in d or L < d[r][0] or (L == d[r][0] and b < d[r][1]): d[r] = (L, b)
        r += x & 1; x = T(x); L += 1
def offsets(q):
    out = []
    for a, d in best.items():
        for r, (L, b) in d.items():
            if r > 2*q: continue
            lhs = 2**L * 3**(2*q - r); rhs = 8**q
            if lhs < rhs or (lhs == rhs and b <= -5): out.append(a); break
    return sorted(out)
exact = {5: [-64,-61,-55,-46,-41,-37,-34,-28,-19,-10,-7,-5,-1,8,17,20,26,35,40,44,53,62], 6: [-64,-61,-55,-46,-41,-37,-34,-28,-19,-10,-7,-5,-1,8,17,20,26,35,40,44,53,62],
         7: [-61,-55,-41,-37,-34,-28,-10,-7,-5,-1,20,26,40,53], 8: [-61,-55,-41,-37,-28,-10,-7,-5,-1,26,53]}
for q in (5, 6):
    pred = [a for a in offsets(q) if abs(a) <= 64]
    print("q = %d (29 and 22 values of u in the exact run): structural set in |a| <= 64 equals the exact all-depth set: %s%s" % (q, pred == exact[q], "" if pred == exact[q] else " ; structural %s" % pred))
print("q, (33/32)^q, structural offsets other than -1, -5, -7, -10 within the window |a| <= %d: count, nearest above Z, nearest in absolute value" % WIN)
for q in list(range(9, 31, 3)) + [40, 50, 60, 70, 78, 90, 100, 128]:
    if q > QMAX: break
    o = [a for a in offsets(q) if a not in (-1, -5, -7, -10)]
    pos = [a for a in o if a > 0]
    print("  %3d  %8.2f  %5d  %s  %s" % (q, (33/32)**q, len(o), min(pos) if pos else "none", min(o, key=abs) if o else "none"))
