"""Independent check of alfredrossi n-ac9231a7ad ("full lap of centres").

beta(n) = min v2 F(X) over F in Z_(2)[u,v] vanishing at the pulled-back centres Z_1..Z_n,
computed as v2 idx(L_nc) - v2 idx(L_nc + Z*1), where L_nc = span of the value vectors
(m(X-Z_j))_j of nonconstant monomials m of degree <= M (anton's cutoff M = n), via echelon
forms mod 2^N. Exactness certificate: sum of pivot valuations < N (then every Smith invariant
of L is < N, so L + 2^N Z^n = L). Centres are computed from the definition (two affine arms),
not from the note's formula (1); (1) is then checked as a side assertion.
Written from the statement only. Python stdlib.
"""
from __future__ import annotations

import sys
from fractions import Fraction


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1 if x else 10**9


def odd_path(x0: int, c: int, nsteps: int) -> tuple[list[int], list[int]]:
    """odd states x_0.. and exponents e_j with 2^{e_j} x_{j+1} = 3 x_j + c."""
    xs, es = [x0], []
    x = x0
    for _ in range(nsteps):
        y = 3 * x + c
        e = v2(y)
        es.append(e)
        x = y >> e
        xs.append(x)
    return xs, es


def centres(xs: list[int], es: list[int], c: int, n: int) -> list[tuple[Fraction, Fraction]]:
    """displacements X - Z_j, j=1..n; arm 1 from x_0 with e_0..e_{j-1}, arm 2 from x_1 with e_1..e_j."""
    out = []
    for j in range(1, n + 1):
        # preimage of 0 under the composed affine map: run inverse maps from 0
        z1 = Fraction(0)
        for i in range(j - 1, -1, -1):
            z1 = (z1 * 2 ** es[i] - c) / 3
        z2 = Fraction(0)
        for i in range(j, 0, -1):
            z2 = (z2 * 2 ** es[i] - c) / 3
        out.append((xs[0] - z1, xs[1] - z2))
    return out


def echelon_val(rows: list[list[int]], ncols: int, N: int) -> tuple[int, int]:
    """sum of pivot valuations of the Z/2^N row module (full column rank expected); also max pivot."""
    mod = 1 << N
    R = [r[:] for r in rows]
    tot, mx = 0, 0
    start = 0
    for col in range(ncols):
        best, bv = -1, N
        for i in range(start, len(R)):
            e = R[i][col] % mod
            if e:
                vv = v2(e)
                if vv < bv:
                    best, bv = i, vv
                    if vv == 0:
                        break
        if best < 0:
            return N * ncols, N  # rank deficient mod 2^N: not certified
        R[start], R[best] = R[best], R[start]
        p = R[start]
        inv = pow(p[col] >> bv, -1, mod)
        tot += bv
        mx = max(mx, bv)
        newR = R[: start + 1]
        for i in range(start + 1, len(R)):
            e = R[i][col] % mod
            if e:
                f = ((e >> bv) * inv) % mod
                r = [(R[i][k] - f * p[k]) % mod for k in range(ncols)]
            else:
                r = R[i]
            if any(r[k] for k in range(col + 1, ncols)):
                newR.append(r)
        R = newR
        start += 1
    return tot, mx


def beta(disp: list[tuple[Fraction, Fraction]], M: int, N: int) -> tuple[int, int, int]:
    mod = 1 << N
    n = len(disp)
    pts = []
    for u, v in disp:
        pu = u.numerator * pow(u.denominator, -1, mod) % mod
        pv = v.numerator * pow(v.denominator, -1, mod) % mod
        pts.append((pu, pv))
    rows = []
    for deg in range(1, M + 1):
        for a in range(deg + 1):
            b = deg - a
            rows.append([pow(pu, a, mod) * pow(pv, b, mod) % mod for pu, pv in pts])
    t1, m1 = echelon_val(rows, n, N)
    t2, m2 = echelon_val([[1] * n] + rows, n, N)
    if t1 >= N:
        raise RuntimeError("not certified: raise N")
    return t1 - t2, t1, N


def check_formula1(xs, es, disp, c):
    """note's (1): X - Z_j = lambda_j U_j, U_j = (x_j, (3x_j+c)/2) when e_0 = 1."""
    A = 0
    bad = 0
    for j, (du, dv) in enumerate(disp, start=1):
        A = sum(es[:j])
        lam = Fraction(2 ** A, 3 ** j)
        if (du, dv) != (lam * xs[j], lam * Fraction(3 * xs[j] + c, 2)):
            bad += 1
    return bad


if __name__ == "__main__":
    x0 = int(sys.argv[1]) if len(sys.argv) > 1 else 27
    ns = [int(t) for t in sys.argv[2].split(",")] if len(sys.argv) > 2 else [2, 5, 10, 20, 30, 40, 41]
    extra = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    xs, es = odd_path(x0, 1, max(ns) + 2)
    print("x_0..:", xs[:8], "e_0..:", es[:8])
    for n in ns:
        disp = centres(xs, es, 1, n)
        bad = check_formula1(xs, es, disp, 1)
        sep = sum(sum(es[:j]) for j in range(1, n + 1))
        N = 64
        while True:
            try:
                b, t1, N = beta(disp, n + extra, N)
                break
            except RuntimeError:
                N *= 2
        print(f"n={n} M={n+extra} sepSumA={sep} beta={b} idx(L_nc)={t1} N={N} formula1_bad={bad}", flush=True)
