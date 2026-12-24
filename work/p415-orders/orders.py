"""Order-m joint closure beta_m (alfredrossi n-0ba9e49bad, table in sec. 4), recomputed independently.

beta_m(n) = v2 of the ideal {F(0)} over F in Z_(2)[u,v] (displacement coordinates from X=(x_0,x_1))
vanishing to order >= m at the centres z_1..z_n (computed from the two affine arms by lap.centres).
Lattice L = Taylor jets (orders h1+h2 < m) at all centres of the nonconstant monomials of degree <= M;
beta_m = v2[L + Z e : L], e = jet of the constant 1. Echelon mod 2^N, certified when the sum of pivot
valuations of L is < N (then 2^N Z^c is inside L). Stdlib only; reuses work/p414-lap/lap.py (ours).
"""
from __future__ import annotations

import os
import sys
from math import comb

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p414-lap"))
from lap import centres, echelon_val, odd_path  # noqa: E402


def beta_m(disp, m: int, M: int, N: int) -> tuple[int, int]:
    mod = 1 << N
    pts = []
    for u, v in disp:
        pts.append((u.numerator * pow(u.denominator, -1, mod) % mod, v.numerator * pow(v.denominator, -1, mod) % mod))
    orders = [(h1, h - h1) for h in range(m) for h1 in range(h + 1)]
    ncols = len(pts) * len(orders)
    rows = []
    for deg in range(1, M + 1):
        for a in range(deg + 1):
            b = deg - a
            row = []
            for pu, pv in pts:
                for h1, h2 in orders:
                    if h1 > a or h2 > b:
                        row.append(0)
                    else:
                        row.append(comb(a, h1) * comb(b, h2) * pow(pu, a - h1, mod) * pow(pv, b - h2, mod) % mod)
            rows.append(row)
    e = [1 if (h1, h2) == (0, 0) else 0 for _ in pts for h1, h2 in orders]
    t1, _ = echelon_val(rows, ncols, N)
    if t1 >= N:
        raise RuntimeError("uncertified")
    t2, _ = echelon_val([e] + rows, ncols, N)
    return t1 - t2, t1


def run(x0: int, ns: list[int], ms: list[int], extra: int) -> dict:
    xs, es = odd_path(x0, 1, max(ns) + 3)
    out = {}
    for n in ns:
        disp = centres(xs, es, 1, n)
        sumA = sum(sum(es[:j]) for j in range(1, n + 1))
        for m in ms:
            N = max(64, 2 * m * sumA + 8)
            while True:
                try:
                    b, t1 = beta_m(disp, m, m * n + extra, N)
                    break
                except RuntimeError:
                    N *= 2
            out[(n, m)] = b
            print(f"n={n} m={m} M={m*n+extra} beta_m={b} m*beta_1={m*out[(n,1)] if (n,1) in out else '?'} "
                  f"m*sumA={m*sumA} N={N} idxL={t1}", flush=True)
    return out


if __name__ == "__main__":
    ns = [int(t) for t in sys.argv[1].split(",")] if len(sys.argv) > 1 else list(range(1, 11))
    ms = [int(t) for t in sys.argv[2].split(",")] if len(sys.argv) > 2 else [1, 2, 3, 4]
    extra = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    run(27, ns, ms, extra)
