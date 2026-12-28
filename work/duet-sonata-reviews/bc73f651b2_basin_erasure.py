# Own finite checks (Sonata) for the remaining rows of the mirror table n-bc73f651b2 (part m-4c1774de2ebe).
import math
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def C(x): return x >> 1 if x % 2 == 0 else 3*x + 1               # ordinary step
# (A) basin floor, V: the set of starts whose ordinary V-orbit meets the orbit of y0 is exactly {2^l y_i} (so density 0),
#     while the right side (1/y0)/(17 A) of the second conjunct is positive. Ordinary lift: odd x -> 2 M(x), even x -> x/2.
for y0 in (15, 21, 27, 99):
    ys = {}; y = y0; path = []
    for _ in range(80):
        t = T(y); ny = t + 1 if t % 2 == 0 else t - 2; ys[y] = ny; path.append(y); y = ny
    orbit_sites = set(path) | {2*ys[v] for v in path}           # ordinary orbit of y0: y_i, 2 y_{i+1}, y_{i+1}, ...
    N = 300000; meet = 0; expected = 0; bad = 0
    pathset = set(path)
    for n in range(1, N + 1):
        x = n; hit = False
        for _ in range(2000):
            if x in orbit_sites: hit = True; break
            if x in (1, 2, 4): break
            x = 2*ys[x] if x in ys else C(x)
        e = n & -n; odd = n // e
        exp_hit = odd in pathset
        meet += hit; expected += exp_hit; bad += hit != exp_hit
    print("(A) V from %d: starts <= %d meeting the path's orbit: %d ; of the form 2^l y_i: %d ; mismatches: %d ; share %.2e" % (y0, N, meet, expected, bad, meet/N))
# (B) erasure, U_j: number of starts that reach a or b under T within t shortcut steps, against 3^(t/2) and 2^t
for j in (0, 1, 3):
    a, b = 265 + 324*j, 313 + 384*j
    level = {a, b}; seen = set(level); rows = []
    for t in range(1, 41):
        nxt = set()
        for v in level:
            nxt.add(2*v)
            if (2*v - 1) % 3 == 0: nxt.add((2*v - 1)//3)
        level = nxt - seen; seen |= level
        if t % 8 == 0: rows.append((t, len(seen), len(seen)/3**(t/2), len(seen)/2**t))
    print("(B) U_%d: starts hitting a or b within t steps (t, count, count/3^(t/2), count/2^t):" % j, ", ".join("(%d, %d, %.3f, %.2e)" % r for r in rows))
# (C) erasure, V: affected starts 2^l y_i (l < t) inside an interval of length 3^p 2^t U, worst translate, against t (1 + p + t + log2 U)
import bisect
ys = []; y = 15
for _ in range(400):
    ys.append(y); t_ = T(y); y = t_ + 1 if t_ % 2 == 0 else t_ - 2
worst = 0.0
for t in (4, 8, 16, 32):
    for p in (0, 1, 2, t//2):
        for U in (1, 16, 1024):
            L = 3**p * 2**t * U
            pts = sorted(v << l for v in ys for l in range(t) if v << l < 10**60)
            best = 0; j0 = 0
            for i in range(len(pts)):
                while pts[i] - pts[j0] >= L: j0 += 1
                best = max(best, i - j0 + 1)
            ratio = best / (t*(1 + p + t + math.log2(U))); worst = max(worst, ratio)
print("(C) V from 15: largest (affected starts in any interval of length 3^p 2^t U) / (t (1 + p + t + log2 U)) over the tested (t, p, U): %.3f" % worst)
