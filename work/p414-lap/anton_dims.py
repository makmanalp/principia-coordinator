"""Check anton msg 083df0d9 on the path from 27 (dates 1..n): over GF(p), p = 2^61-1 and 2^31-1,
dim W_I = 1 + n(n+1)/2; l_i W_{I-i} + l_j W_{I-j} = W_I^0 (rank n(n+1)/2 and inclusion);
intersection dim = dim W_{I-{i,j}}; plus the norm inequality 2^n + 3P n(n+1) C^{n-1}/4 <= C^n
(exact integers) and rho_i x_i >= 1, ||l_i||_1 <= 3P. Stdlib, from the statement only."""
from __future__ import annotations

import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(__file__))
from lap import centres, odd_path  # noqa: E402


def mons(D):
    return [(a, d - a) for d in range(D + 1) for a in range(d + 1)]


def rank_and_kernel(rows, ncols, p, want_kernel=False):
    R = [r[:] for r in rows]
    piv_cols, r0 = [], 0
    for col in range(ncols):
        pr = next((i for i in range(r0, len(R)) if R[i][col] % p), None)
        if pr is None:
            continue
        R[r0], R[pr] = R[pr], R[r0]
        inv = pow(R[r0][col], -1, p)
        R[r0] = [x * inv % p for x in R[r0]]
        for i in range(len(R)):
            if i != r0 and R[i][col] % p:
                f = R[i][col]
                R[i] = [(a - f * b) % p for a, b in zip(R[i], R[r0])]
        piv_cols.append(col)
        r0 += 1
    if not want_kernel:
        return r0, None
    free = [c for c in range(ncols) if c not in piv_cols]
    ker = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = (-R[i][fc]) % p
        ker.append(v)
    return r0, ker


def W(pts, D, p):
    ms = mons(D)
    rows = [[pow(u, a, p) * pow(v, b, p) % p for (a, b) in ms] for (u, v) in pts]
    _, ker = rank_and_kernel(rows, len(ms), p, True) if rows else (0, [[int(i == j) for j in range(len(ms))] for i in range(len(ms))])
    return ker


def mul_lin(poly, D, ly, lx, p):
    """poly (deg <= D-1, coeffs over mons(D-1)) times (ly*u - lx*v) -> coeffs over mons(D)."""
    src, dst = mons(D - 1), {m: i for i, m in enumerate(mons(D))}
    out = [0] * len(dst)
    for cf, (a, b) in zip(poly, src):
        if cf:
            out[dst[(a + 1, b)]] = (out[dst[(a + 1, b)]] + cf * ly) % p
            out[dst[(a, b + 1)]] = (out[dst[(a, b + 1)]] - cf * lx) % p
    return out


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    xs, es = odd_path(27, 1, nmax + 3)
    bad = 0
    for p in (2**61 - 1, 2**31 - 1):
        for n in range(2, nmax + 1):
            disp = centres(xs, es, 1, n)
            pts = [(u.numerator * pow(u.denominator, -1, p) % p, v.numerator * pow(v.denominator, -1, p) % p) for u, v in disp]
            I = list(range(n))
            WI = W(pts, n, p)
            ok_dim = len(WI) == 1 + n * (n + 1) // 2
            pairs = list(itertools.combinations(I, 2))
            random.seed(n)
            for i, j in random.sample(pairs, min(4, len(pairs))):
                xi, yi = xs[i + 1], (3 * xs[i + 1] + 1) // 2
                xj, yj = xs[j + 1], (3 * xs[j + 1] + 1) // 2
                Wi = W([pts[k] for k in I if k != i], n - 1, p)
                Wj = W([pts[k] for k in I if k != j], n - 1, p)
                Wij = W([pts[k] for k in I if k not in (i, j)], n - 2, p)
                Avecs = [mul_lin(f, n, yi, xi, p) for f in Wi]
                Bvecs = [mul_lin(f, n, yj, xj, p) for f in Wj]
                rA, _ = rank_and_kernel(Avecs, len(mons(n)), p)
                rB, _ = rank_and_kernel(Bvecs, len(mons(n)), p)
                rAB, _ = rank_and_kernel(Avecs + Bvecs, len(mons(n)), p)
                # inclusion in W_I^0: vanish at 0 (constant coeff index 0) and at all points
                ms = mons(n)
                incl = all(f[0] == 0 and all(sum(cf * pow(u, a, p) * pow(v, b, p) for cf, (a, b) in zip(f, ms)) % p == 0 for (u, v) in pts) for f in Avecs + Bvecs)
                inter = rA + rB - rAB
                good = ok_dim and incl and rAB == n * (n + 1) // 2 and inter == len(Wij)
                bad += not good
                print(f"p={p} n={n} (i,j)=({i+1},{j+1}) dimW={len(WI)} rank(A+B)={rAB} target={n*(n+1)//2} inter={inter} dimW_ij={len(Wij)} incl={incl} {'OK' if good else 'FAIL'}")
    # norm inequality and side facts
    for K in range(1, 301):
        for P in (1, 3, 27, 10**6, 10**40):
            C = 4 + 3 * P * K * (K + 1)
            for n in range(1, K + 1, max(1, K // 25)):
                if 4 * 2**n + 3 * P * n * (n + 1) * C ** (n - 1) > 4 * C**n:
                    bad += 1
                    print("norm FAIL", K, P, n)
    xs, es = odd_path(27, 1, 45)
    P = max(xs[:43])
    disp = centres(xs, es, 1, 41)
    print("min rho_i x_i on path27 dates 1..41:", float(min(u for u, _ in disp)), " max ||l_i||_1/(3P):", max((5 * x + 1) / 2 for x in xs[1:42]) / (3 * P))
    print("TOTAL FAIL", bad)
