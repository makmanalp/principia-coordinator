"""Independent check of the two-centre valuation formula (alfredrossi, msg f8af4047)
and of anton's global gcd form (msg 3f2a1609). Written from the statements only.

Evaluation ideal: {P(X) : P in Z[x,y], P vanishes to order m at A and order n at B}.
Computed directly: integer kernel (unimodular column reduction) of the Taylor-coefficient
conditions on polynomials of degree <= D, then gcd of the kernel basis evaluated at X.
"""
from __future__ import annotations

import random
import sys
from fractions import Fraction
from math import comb, gcd

INF = 10**9
STATS = {'odd>1': 0, 'v2>Tu': 0}


def vp(n: int | Fraction, p: int) -> int:
    if n == 0:
        return INF
    if isinstance(n, Fraction):
        return vp(n.numerator, p) - vp(n.denominator, p)
    k = 0
    n = abs(n)
    while n % p == 0:
        n //= p
        k += 1
    return k


def monomials(D: int) -> list[tuple[int, int]]:
    return [(a, b) for a in range(D + 1) for b in range(D + 1 - a)]


def conditions(c: tuple[Fraction, Fraction], order: int, mons: list[tuple[int, int]]) -> list[list[int]]:
    """Rows: Taylor coefficient of (x-c1)^i (y-c2)^j, i+j < order, cleared to integers."""
    rows = []
    for i in range(order):
        for j in range(order - i):
            row = []
            for a, b in mons:
                if a >= i and b >= j:
                    row.append(Fraction(comb(a, i) * comb(b, j)) * c[0] ** (a - i) * c[1] ** (b - j))
                else:
                    row.append(Fraction(0))
            den = 1
            for e in row:
                den = den * e.denominator // gcd(den, e.denominator)
            rows.append([int(e * den) for e in row])
    return rows


def int_kernel(M: list[list[int]], N: int) -> list[list[int]]:
    """Basis of Z^N ∩ ker M via unimodular column operations (U tracks them)."""
    A = [row[:] for row in M]
    U = [[int(i == j) for j in range(N)] for i in range(N)]  # columns of U
    piv = 0
    for r in range(len(A)):
        if piv >= N:
            break
        # gcd-reduce entries A[r][piv:] into column piv
        while True:
            nz = [c for c in range(piv, N) if A[r][c] != 0]
            if not nz:
                break
            c0 = min(nz, key=lambda c: abs(A[r][c]))
            # swap c0 to piv
            for row in A:
                row[piv], row[c0] = row[c0], row[piv]
            for row in U:
                row[piv], row[c0] = row[c0], row[piv]
            done = True
            for c in range(piv + 1, N):
                if A[r][c] != 0:
                    q = A[r][c] // A[r][piv]
                    for row in A:
                        row[c] -= q * row[piv]
                    for row in U:
                        row[c] -= q * row[piv]
                    if A[r][c] != 0:
                        done = False
            if done:
                break
        if any(A[r][c] != 0 for c in range(piv, N)):
            piv += 1
    # columns piv.. of A are zero on all rows processed; verify
    ker = []
    for c in range(piv, N):
        assert all(A[r][c] == 0 for r in range(len(A)))
        ker.append([U[i][c] for i in range(N)])
    return ker


def eval_ideal(A, B, X, m: int, n: int, D: int) -> int:
    mons = monomials(D)
    M = conditions(A, m, mons) + conditions(B, n, mons)
    ker = int_kernel(M, len(mons))
    g = 0
    for v in ker:
        val = sum(Fraction(cf) * X[0] ** a * X[1] ** b for cf, (a, b) in zip(v, mons))
        assert val.denominator == 1
        g = gcd(g, int(val))
    return g


def formula(A, B, X, m, n, p) -> int:
    vec = lambda P, R: (P[0] - R[0], P[1] - R[1])
    vv = lambda w: min(vp(w[0], p), vp(w[1], p))
    al = vv(vec(X, A))
    be = vv(vec(X, B))
    XA, XB = vec(X, A), vec(X, B)
    det = XA[0] * XB[1] - XA[1] * XB[0]
    vd = vp(det, p)
    h = INF if vd >= INF else vd - vv(vec(B, A))
    r = min(m, n)
    tot = (m - r) * al + (n - r) * be + r * min(h, al + be)
    return min(tot, INF)


def rand_pt(p: int, base, rng) -> tuple[int, int]:
    k = rng.randint(0, 3)
    return (base[0] + p**k * rng.randint(-6, 6), base[1] + p**rng.randint(0, 3) * rng.randint(-6, 6))


def local_test(ntrials: int, seed: int, primes=(2, 5, 7), denom3: bool = False):
    rng = random.Random(seed)
    bad = 0
    tested = 0
    coll = 0
    for _ in range(ntrials):
        p = rng.choice(primes)
        m, n = rng.randint(0, 3), rng.randint(1, 3)
        X = (rng.randint(-20, 20), rng.randint(-20, 20))
        A = rand_pt(p, X, rng)
        B = rand_pt(p, A if rng.random() < .5 else X, rng)
        if rng.random() < 0.25:  # force collinear X on line AB
            t = rng.randint(-3, 3)
            X = (A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1]))
        if A == B or X == A or X == B:
            continue
        Af = (Fraction(A[0]), Fraction(A[1]))
        Bf = (Fraction(B[0]), Fraction(B[1]))
        if denom3:  # broken input: centres with a 3 in the denominator, p = 3
            Af = (Af[0] + Fraction(1, 3), Af[1])
        D = m + n + 1
        g = eval_ideal(Af, Bf, (Fraction(X[0]), Fraction(X[1])), m, n, D)
        g2 = eval_ideal(Af, Bf, (Fraction(X[0]), Fraction(X[1])), m, n, D + 1)
        assert vp(g, p) == vp(g2, p), "degree not stable"
        direct = vp(g, p)
        pred = formula(Af, Bf, (Fraction(X[0]), Fraction(X[1])), m, n, p)
        tested += 1
        XA = (X[0] - A[0], X[1] - A[1]); XB = (X[0] - B[0], X[1] - B[1])
        coll += XA[0] * XB[1] == XA[1] * XB[0]
        if direct != pred:
            bad += 1
            if bad <= 3:
                print("  mismatch", dict(p=p, m=m, n=n, A=A, B=B, X=X, direct=direct, formula=pred))
    return tested, coll, bad


def syr(x: int) -> tuple[int, int]:
    y = 3 * x + 1
    e = 0
    while y % 2 == 0:
        y //= 2
        e += 1
    return y, e


def anton_test(ntrials: int, seed: int, general_orders: bool = False):
    rng = random.Random(seed)
    bad = tested = 0
    for _ in range(ntrials):
        X = (2 * rng.randint(0, 200) + 1, 2 * rng.randint(0, 200) + 1)
        if X[0] == X[1]:
            continue
        u = rng.randint(2, 6)
        t = rng.randint(1, u - 1)
        st = [[X[0]], [X[1]]]
        T = [[0], [0]]
        for j in range(2):
            x = X[j]
            for _ in range(u):
                x, e = syr(x)
                st[j].append(x)
                T[j].append(T[j][-1] + e)
        Z = lambda s: (Fraction(X[0]) - Fraction(2 ** T[0][s] * st[0][s], 3**s),
                       Fraction(X[1]) - Fraction(2 ** T[1][s] * st[1][s], 3**s))
        Zt, Zu = Z(t), Z(u)
        m, n = (rng.randint(1, 3), rng.randint(1, 3)) if general_orders else (1, 1)
        direct = eval_ideal(Zt, Zu, (Fraction(X[0]), Fraction(X[1])), m, n, m + n + 1)
        Tt = min(T[0][t], T[1][t]); Tu = min(T[0][u], T[1][u])
        a, b = 2 ** (T[0][t] - Tt), 2 ** (T[1][t] - Tt)
        x, y = st[0][t], st[1][t]
        gt = gcd(a * x, b * y)
        gu = gcd(2 ** (T[0][u] - Tu) * st[0][u], 2 ** (T[1][u] - Tu) * st[1][u])
        C = 2 ** (T[0][u] - T[0][t]) * st[0][u] - 3 ** (u - t) * x
        Dd = 2 ** (T[1][u] - T[1][t]) * st[1][u] - 3 ** (u - t) * y
        dd = gcd(C, Dd)
        Delta = x * Dd - y * C
        G = gcd(2 ** (Tt + Tu) * gt * gu, 2**Tt * a * b * Delta // dd)
        r = min(m, n)
        pred = G**r * (2**Tt * gt) ** (m - r) * (2**Tu * gu) ** (n - r)
        tested += 1
        STATS['odd>1'] += (G // 2**vp(G, 2)) > 1 and r == 1
        STATS['v2>Tu'] += vp(G, 2) > Tu
        if direct != pred:
            bad += 1
            if bad <= 3:
                print("  anton mismatch", dict(X=X, t=t, u=u, m=m, n=n, direct=direct, pred=pred))
    return tested, bad


if __name__ == "__main__":
    nt = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    print("local formula, p in {2,5,7}:", local_test(nt, 1))
    print("local formula, p = 3, integer centres:", local_test(nt // 3, 2, primes=(3,)))
    print("BROKEN: p = 3, centre A + (1/3, 0):", local_test(nt // 3, 3, primes=(3,), denom3=True))
    print("anton global gcd, orders (1,1):", anton_test(nt // 3, 4))
    print("  stats (nontrivial odd part, 2-part above T_u):", STATS)
    print("anton global, my reading for orders (m,n):", anton_test(nt // 5, 5, general_orders=True))
