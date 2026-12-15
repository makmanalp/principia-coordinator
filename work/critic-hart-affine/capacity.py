#!/usr/bin/env python3
"""H(h,c) = lim_j E| h + p_j(3^h u + c) - p_j(u) | for u Haar on Z_2 (the "Haar capacity" of n-66b66b0cfd, Part II),
and the survival probability Pr(tau > j) of the pair chain of Appendix A (balanced merger = identical affine forms).
Exact dynamic programme on the relation chain (m, b):  higher = 3^m * lower + b, fair letters. Stdlib only.
Update (Appendix A, section 1): a = lower mod 2 (fair), c = a + b mod 2, m' = m + c - a,
  m' >= 0: b'' = (3^c b + c - 3^m' a)/2 ;  m' < 0 (m = 0, a = 1, c = 0): swap, m'' = 1, b'' = (1 - 3b)/2.
Also checks the two one-step bounds used in the paper:  L' <= (3^a/2) L + 1/2 at positive grade (Appendix),
and |b''|/3^m' <= 3^a U/2 + 1 (Part IV), U = |b|/3^m.
Usage: capacity.py h c depth
"""
import sys
from fractions import Fraction

def step(m, b, a):
    c = (a + b) & 1
    m2 = m + c - a
    if m2 >= 0:
        num = 3 ** c * b + c - 3 ** m2 * a
        assert num % 2 == 0
        return m2, num // 2, False
    num = 1 - 3 * b
    assert num % 2 == 0
    return 1, num // 2, True

def run(h, c, depth, prune=1e-13):
    dist = {(h, c): 1.0}
    out = []
    worst = 0.0
    for j in range(1, depth + 1):
        new = {}
        for (m, b), p in dist.items():
            if m == 0 and b == 0:
                new[(0, 0)] = new.get((0, 0), 0.0) + p
                continue
            for a in (0, 1):
                m2, b2, swapped = step(m, b, a)
                # one-step bounds, exact rationals
                U = Fraction(abs(b), 3 ** m); U2 = Fraction(abs(b2), 3 ** m2)
                assert U2 <= Fraction(3 ** a, 2) * U + 1, (m, b, a)
                if m > 0:
                    assert U2 <= Fraction(3 ** a, 2) * U + Fraction(1, 2), (m, b, a)
                new[(m2, b2)] = new.get((m2, b2), 0.0) + p / 2
        dist = {k: v for k, v in new.items() if v > prune}
        surv = 1.0 - dist.get((0, 0), 0.0)
        Em = sum(m * p for (m, b), p in dist.items())
        out.append((j, surv, Em, len(dist)))
    return out

if __name__ == "__main__":
    h, c, depth = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for j, surv, Em, n in run(h, c, depth):
        if j % 8 == 0 or j == depth:
            print("(h,c)=(%d,%d) j=%3d  Pr(tau>j)=%.5f  sqrt(j)Pr=%.4f  E|m_j|=%.4f  states=%d" % (h, c, j, surv, j ** 0.5 * surv, Em, n))
