"""Lemmas 1-3 of erichou's outline, exact integer/rational arithmetic.
Series via the log-derivative recurrence H' * Den = H * Num (O(1) bigint ops per coefficient)."""
from fractions import Fraction as Fr
from math import comb
import sys

def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pscale(c, p): return [c * x for x in p]

def series(h0, Num, Den, n):
    """coefficients h_0..h_n of H with H' Den = H Num, H(0)=h0 (Fractions)."""
    h = [Fr(h0)]
    for k in range(n):
        s = sum(h[i] * Num[k - i] for i in range(max(0, k - len(Num) + 1), k + 1))
        s -= sum((i + 1) * h[i + 1] * Den[k - i] for i in range(max(0, k - len(Den) + 1), k))
        h.append(s / ((k + 1) * Den[0]))
    return h

def vp(x: Fr, p: int) -> int:
    if x == 0: return 10 ** 9
    v = 0; n, d = x.numerator, x.denominator
    while n % p == 0: n //= p; v += 1
    while d % p == 0: d //= p; v -= 1
    return v

def setup(r):
    # N = prod (x-b)^m over roots; R1=(x-28)(x-42), R2=(x-30)(x-40), R3=(x-35)^2
    roots = {28: r[0], 42: r[0], 30: r[1], 40: r[1], 35: 2 * r[2]}
    Dn = [1]
    for b in roots: Dn = pmul(Dn, [-b, 1])
    E = [0]
    for b, m in roots.items():
        t = [m]
        for b2 in roots:
            if b2 != b: t = pmul(t, [-b2, 1])
        E = padd(E, t)
    n0 = 1
    for b, m in roots.items(): n0 *= (-b) ** m
    return roots, Dn, E, n0

def run(P, r, full=False):
    assert sum(r) * 2 == 3 * P
    roots, Dn, E, n0 = setup(r)
    # G = N (70-x)^{-(P+1)}: G'/G = E/Dn + (P+1)/(70-x)
    Den = pmul(Dn, [70, -1])
    Num = padd(pmul(E, [70, -1]), pscale(P + 1, Dn))
    g = series(Fr(n0, 70 ** (P + 1)), Num, Den, P)   # g_k = A_{P+1-k}
    A = {P + 1 - k: g[k] for k in range(P + 1)}
    # valuations of A_l / 840^(l-1)
    tab = {2: (1, 3, (3, 4, 0)), 3: (0, 1, (1, 1, 0)), 5: (1, 1, (0, 2, 2)), 7: (1, 1, (2, 0, 2))}
    out = {}
    for p, (gam, beta, al) in tab.items():
        pred = sum(a * ri for a, ri in zip(al, r)) - (gam + beta) * P - gam
        actual = min(vp(A[l] / Fr(840) ** (l - 1), p) for l in A)
        out[p] = (pred, actual)
    # other primes never in denominators
    other = all(all(q in (1,) for q in [A[l].denominator // (2 ** vp(Fr(A[l].denominator), 2) if False else 1)]) for l in A)
    dens_ok = True
    for l in A:
        d = A[l].denominator
        for p in (2, 3, 5, 7):
            while d % p == 0: d //= p
        dens_ok &= (d == 1)
    # A_1 via (4.1): H = prod G_i^{r_i} (1+t)^{-P}; H'/H = sum r_i G_i'/G_i - P/(1+t)
    cs = (1176, 1200, 1225)
    Gs = [[c, 2 * c - 4900, c] for c in cs]
    DenH = [1, 1]
    for G in Gs: DenH = pmul(DenH, G)
    NumH = pscale(-P, Gs[0][:]); NumH = pmul(pmul(NumH, Gs[1]), Gs[2])
    for i, G in enumerate(Gs):
        t = pscale(r[i], [G[1], 2 * G[2]])
        for j, G2 in enumerate(Gs):
            if j != i: t = pmul(t, G2)
        t = pmul(t, [1, 1])
        NumH = padd(NumH, t)
    h = series(Fr(cs[0] ** r[0] * cs[1] ** r[1] * cs[2] ** r[2]), NumH, DenH, P)
    A1_41 = h[P] / Fr(70) ** (2 * P + 1)
    signs_ok = all((x >= 0) == (k % 2 == 0) or x == 0 for k, x in enumerate(h))
    return A, out, dens_ok, A1_41, signs_ok, h

if __name__ == "__main__":
    import math
    for P in map(int, sys.argv[1:]):
        if P % 2048 == 0:
            r = (507 * P // 1024, 512 * P // 1024, 517 * P // 1024)
        else:
            r = (P // 2 - 2, P // 2, P // 2 + 2)
        A, out, dens_ok, A1_41, signs_ok, h = run(P, r)
        print(f"P={P} r={r}")
        for p, (pred, act) in out.items():
            print(f"   p={p}: predicted min v_p(A_l/840^(l-1)) >= {pred}, actual min = {act}  {'OK' if act >= pred else 'FAIL'}{' (attained)' if act == pred else ''}")
        print("   only 2,3,5,7 in denominators:", dens_ok)
        print("   A_1 (3.2) == A_1 (4.1):", A[1] == A1_41, "  A_1 > 0:", A[1] > 0, "  H coeff signs (-1)^m:", signs_ok)
        if P % 2048 == 0:
            Q = 2 ** (527 * P // 1024) * 3 ** (5 * P // 1024)
            ints = all((70 * Q * A[l] / Fr(840) ** (l - 1)).denominator == 1 for l in A)
            print("   70 Q A_l / 840^(l-1) integer for all l:", ints)
            # Lemma 3: log A_1 vs P f_- - log 95
            lA = math.log(A[1].numerator) - math.log(A[1].denominator)
            fm = (507*math.log(3551)+512*math.log(3575)+517*math.log(3600))/1024 - math.log(2375)
            print(f"   log A_1 = {lA:.4f}  <=  P f_- - log 95 = {P*fm - math.log(95):.4f}: {lA <= P*fm - math.log(95)}")
