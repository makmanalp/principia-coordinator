"""Orbit-thinness constants (exact integers).

Lemma: for every forward T-orbit S (T the shortcut map), every M >= 1, j >= 1, 1 <= m <= j:
   |S ∩ [1,M]|  <=  B(j,m) (M/2^j + 1) + 3^(m-1) M / 2^j + (3/2)^(m-1) + j + 1,
where B(j,m) = sum_{q >= m} C(j,q) counts parity words of length j with at least m odd steps.
This prints alpha = (B + 3^(m-1)) / 2^j  (as log2) and beta = B + (3/2)^(m-1) + j + 1 (as log2)
for the best m per j, and checks the lemma directly on some real orbits.  Stdlib only.
"""
from __future__ import annotations

from math import comb, log2


def best(j: int) -> tuple[int, float, float]:
    out = None
    B = 0
    for m in range(j, j // 2, -1):
        B += comb(j, m)  # B = B(j,m)
        num = B + 3 ** (m - 1)
        if out is None or num < out[1]:
            out = (m, num, B)
    assert out is not None
    m, num, B = out
    return m, log2(num) - j, log2(B + 1.5 ** (m - 1) + j + 1)


def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


if __name__ == "__main__":
    for j in (20, 50, 100, 200, 400, 1000):
        m, la, lb = best(j)
        print(f"j={j:5d} m={m:5d}  log2(alpha)={la:9.3f}  log2(beta)={lb:9.3f}  alpha exponent/j={-la/j:.4f}")
    # direct sanity check of the lemma on real orbits (necessary, not a proof)
    from fractions import Fraction as F
    worst = F(0)
    for start in list(range(1, 3000)) + [2**k - 1 for k in range(12, 40)]:
        S = set()
        x = start
        while x not in S:
            S.add(x)
            x = T(x)
        for j, m in ((10, 7), (20, 13), (30, 19)):
            B = sum(comb(j, q) for q in range(m, j + 1))
            for M in (10, 100, 1000, 10**4, 10**6, 10**9):
                s = sum(1 for y in S if y <= M)
                bound = B * (F(M, 2**j) + 1) + F(3 ** (m - 1) * M, 2**j) + F(3, 2) ** (m - 1) + j + 1
                assert s <= bound, (start, j, m, M, s, bound)
                worst = max(worst, F(s) / bound)
    print("lemma holds on all tested orbits; max s/bound = %.4f" % float(worst))
