# Own test (Sonata) of WindowCollision.collision on Rossi's controls, for the mirror table n-bc73f651b2 (part m-4c1774de2ebe).
# Lean statement: for all t, l and every S inside range(2^t) x range(2^l),
#     sum over a < 2^l of #{p in S : M^t(p.1 + 2^t p.2) mod 2^l = a}^2  <=  2^t #S.
# With S the whole window the left side is sum_a c_a^2 with sum_a c_a = 2^(t+l), so by Cauchy the inequality holds iff c_a = 2^t for
# every a. So the statement fails for a map M as soon as some (t, l) has M^t on [0, 2^(t+l)) not uniform modulo 2^l.
import sys
import numpy as np
def Tarr(x): return np.where(x & 1 == 1, (3*x + 1) >> 1, x >> 1)
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def first_failure(patch, tmax, lmax, wmax):
    # patch: dict site -> new output. Search (t, l) by increasing window size.
    best = None
    for tot in range(2, wmax + 1):
        for t in range(1, min(tmax, tot - 1) + 1):
            l = tot - t
            if l > lmax: continue
            x = np.arange(1 << tot, dtype=np.int64); cur = x.copy()
            keys = np.array(sorted(patch), dtype=np.int64); vals = np.array([patch[k] for k in sorted(patch)], dtype=np.int64)
            for _ in range(t):
                nxt = Tarr(cur)
                pos = np.searchsorted(keys, cur); pos[pos == len(keys)] = 0
                hit = keys[pos] == cur
                nxt[hit] = vals[pos[hit]]
                cur = nxt
            c = np.bincount(cur & ((1 << l) - 1), minlength=1 << l)
            if not (c == (1 << t)).all():
                lhs = int((c.astype(object)**2).sum()); rhs = (1 << t) * (1 << tot)
                return t, l, lhs, rhs, int(c.max()), int(c.min())
    return None
print("U_j: first (t, l) by window size where the full window violates collision; lhs = sum c_a^2, rhs = 2^t #S")
for j in list(range(0, 12)) + [15, 31, 50, 100]:
    a, b = 265 + 324*j, 313 + 384*j
    r = first_failure({a: T(b), b: T(a)}, 14, 24, 23)
    print("  j = %3d (a = %d, b = %d): %s" % (j, a, b, "t = %d, l = %d: lhs %d > rhs %d (counts range %d..%d, uniform would be %d)" % (r[0], r[1], r[2], r[3], r[5], r[4], 1 << r[0]) if r else "no failure found with t + l <= 23"))
print("V: same search")
for y0 in (15, 21, 27, 33, 39, 99, 1005):
    patch = {}; y = y0
    for _ in range(60):
        t_ = T(y); ny = t_ + 1 if t_ % 2 == 0 else t_ - 2; patch[y] = ny; y = ny
    r = first_failure(patch, 14, 24, 22)
    print("  seed %4d: %s" % (y0, "t = %d, l = %d: lhs %d > rhs %d (counts range %d..%d)" % (r[0], r[1], r[2], r[3], r[5], r[4]) if r else "no failure found"))
