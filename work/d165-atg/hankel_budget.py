"""Three-place budget of Hankel minors along one 3x+d (or qx+d) orbit.

Sequence: n_0, n_1 = T(n_0), ...  with T(n) = n/2 (even) or (q*n+d)/2 (odd).
v_l = parity of n_l, m_l = number of odd steps before l.
b_l = n_l / q^{m_l}   (a 2-adic integer, real size ~ c_l / 2^l),
a_l = d * v_l / q^{m_l+1}  (zero or an S-unit times d),   2 b_{l+1} = b_l + a_l.

For r = 1..R we compute D_r = det [b_{i+j}]_{i,j<r} exactly and print
  log2|D_r|,  v_2(D_r),  v_q(D_r),  and the "excess"
  = log2 of the part of D_r prime to 2q (a positive integer, so excess >= 0),
compared with the termwise budget  sum_i log2 n_{2i}  (diagonal transversal).
Also the F_2 rank of the parity Hankel matrix [v_{i+j}].
Usage: python3 -I hankel_budget.py N0 [R] [q] [d]
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import log2


def orbit(n0: int, steps: int, q: int, d: int) -> tuple[list[int], list[int], list[int]]:
    ns, vs, ms = [], [], []
    n, m = n0, 0
    for _ in range(steps):
        ns.append(n)
        v = n & 1
        vs.append(v)
        ms.append(m)
        if v:
            n = (q * n + d) // 2
            m += 1
        else:
            n //= 2
    return ns, vs, ms


def det_frac(mat: list[list[Fraction]]) -> Fraction:
    a = [row[:] for row in mat]
    n = len(a)
    det = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            a[c], a[p] = a[p], a[c]
            det = -det
        det *= a[c][c]
        inv = 1 / a[c][c]
        for r in range(c + 1, n):
            if a[r][c] != 0:
                f = a[r][c] * inv
                for k in range(c, n):
                    a[r][k] -= f * a[c][k]
    return det


def val(x: int, p: int) -> int:
    x = abs(x)
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def rank_f2(rows: list[int]) -> int:
    rows = rows[:]
    rk = 0
    width = max((r.bit_length() for r in rows), default=0)
    for bit in range(width):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1:
                rows[i] ^= rows[rk]
        rk += 1
    return rk


def main() -> None:
    n0 = int(sys.argv[1])
    big_r = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    q = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    d = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    ns, vs, ms = orbit(n0, 2 * big_r + 2, q, d)
    b = [Fraction(ns[l], q ** ms[l]) for l in range(len(ns))]
    print(f"# n0={n0} map=({q}x+{d})/2  max n on window = 2^{log2(max(ns)):.1f}")
    print("# r  log2|D_r|   v2   vq   excess   budget=sum log2 n_(2i)   F2rank(parity Hankel)")
    for r in range(1, big_r + 1):
        mat = [[b[i + j] for j in range(r)] for i in range(r)]
        dr = det_frac(mat)
        f2 = rank_f2([sum(vs[i + j] << j for j in range(r)) for i in range(r)])
        if dr == 0:
            print(f"{r:3d}  D_r = 0   F2rank={f2}")
            continue
        num, den = dr.numerator, dr.denominator
        v2 = val(num, 2) - val(den, 2)
        vq = val(num, q) - val(den, q)
        l2 = log2(abs(num)) - log2(den)
        excess = l2 - v2 - vq * log2(q)
        budget = sum(log2(ns[2 * i]) for i in range(r))
        print(f"{r:3d}  {l2:10.2f}  {v2:4d} {vq:5d}   {excess:10.2f}   {budget:10.2f}   {f2}")


if __name__ == "__main__":
    main()
