# Own controls (Sonata) for the referee of n-f1f4522733 (part m-d82c39a23502).
# Maps: "c" Collatz shortcut (odd: (3x+1)/2, even: x/2); "m" 3x-1 shortcut (odd: (3x-1)/2, even: x/2);
#       "u" ceil(3x/2) (odd: (3x+1)/2, even: 3x/2: every step multiplies by 3/2).
import math, random
from fractions import Fraction as Fr
def step(x, kind):
    if kind == "u": return (3*x + (x & 1))//2
    if x % 2 == 0: return x//2
    return (3*x + 1)//2 if kind == "c" else (3*x - 1)//2
def row(x, L, kind):
    """L steps from x: returns (h, B, end) with end = (3^h x + B)/2^L."""
    y = x; h = 0
    for _ in range(L):
        if kind == "u" or y % 2: h += 1
        y = step(y, kind)
    return h, y * 2**L - 3**h * x, y
def rank(rows):
    M = [[Fr(v) for v in r] for r in rows]; rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]/M[rk][c]; M[i] = [a - f*b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
# (A) 3x-1 on the cycle 5 -> 7 -> 10 -> 5: k equal rows (OOE)^n. Hypotheses and conclusion of the theorem.
print("(A) 3x-1, start m = 5, rows (OOE)^n, k = 4 rows, d = 1 (all constants equal)")
for n in (2, 5, 10, 20):
    L = 3*n; k = 4; x = 5; Bs = []; Xs = [Fr(5)]
    for i in range(k):
        h, B, x = row(x, L, "m"); Bs.append(B)
    p, q = 3**h, 2**L; r = Fr(q, p)
    for i in range(1, k + 1): Xs.append(5 + sum(r**s * Fr(Bs[s], p) for s in range(i)))
    print("    n = %2d: L = %d, h = %d, h log2 3 - L = %.2f (expanding); B/3^h = %.4f (negative, bounded); X_1/m = %.4g, X_4/m = %.4g (the proof needs 1 <= X_i/m <= 1 + O(1)/m);  kL = %d against log2 m + d h log2 3 = %.1f: bound %s" % (
        n, L, h, h*math.log2(3) - L, Bs[0]/p, float(Xs[1]/5), float(Xs[4]/5), k*L, math.log2(5) + h*math.log2(3), "HOLDS" if k*L <= math.log2(5) + h*math.log2(3) else "FAILS"))
# the forms r^v X_{i(v)} at a cut: on the points of this family they are proportional (value 5 r^(v+i)), so not independent on P
n = 3; L = 3*n; h, B, _ = row(5, L, "m"); r = Fr(2**L, 3**h)
vals = [(v, 3 - v, r**v * (5 + sum(r**s * Fr(B, 3**h) for s in range(3 - v)))) for v in range(0, 3)]
print("    cut t in (2,3), forms r^v X_(3-v), v = 0, 1, 2, evaluated at the point for n = 3: all equal: %s (value 5 r^3 = %s)" % (len({str(t[2]) for t in vals}) == 1, 5*r**3 == vals[0][2]))
# (B) ceil(3x/2): hypotheses hold (h = L, constants in [0, 3^h)), so the bound must hold too. Least m whose first k rows are equal.
print("(B) ceil(3x/2): every row has h = L; least positive m whose first k rows of length L have equal constants (d = 1)")
for kind, name in (("u", "ceil(3x/2)"), ("c", "3x+1")):
    for k in (2, 3):
        for L in (4, 6, 8) if k == 2 else (4, 5):
            best = None
            for m in range(1, 1 << (k*L + 2)):
                x = m; h0, B0, x = row(m, L, kind); ok = True
                if h0 * math.log2(3) <= L: continue
                for _ in range(k - 1):
                    h, B, x = row(x, L, kind)
                    if h != h0 or B != B0: ok = False; break
                if ok:
                    slack = math.log2(m) + h0*math.log2(3) - k*L
                    if best is None or slack < best[0]: best = (slack, m, h0)
            print("    %-10s k = %d, L = %d: least slack log2 m + h log2 3 - kL over all m < 2^(kL+2) with k equal expanding rows: %.2f (m = %d, h = %d)" % (name, k, L, best[0], best[1], best[2]))
