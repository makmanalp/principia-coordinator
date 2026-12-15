#!/usr/bin/env python3
"""abc map, check 2 (Dingus113). Stdlib, exact integers.
For D = |2^A - 3^k| at continued-fraction convergents A/k of log2(3):
  loss = A - log2 D   (bits lost against 2^A).
Baker/Rhin shape: loss <= 13.3*log2(A) + O(1).   abc shape (eps = 1/(n+1), constant K):
  loss <= eps/(1+eps) * A + (log2 K)/(1+eps) + log2 6,   log2 K = 2^(2^(12n+90)).
So abc on the cycle denominator is weaker than what is already used, in shape and in constant."""
import math
from fractions import Fraction
def convergents(n):
    # continued fraction of log2(3) from exact integer comparisons of 2^a vs 3^b
    num, den = 3, 2   # x = log2(3): 2^x = 3 ; standard algorithm on (base, target)
    out = []; h0, h1, k0, k1 = 0, 1, 1, 0
    a_b = (2, 3)      # find x with base^x = target
    base, target = Fraction(2), Fraction(3)
    for _ in range(n):
        q = 0
        while base ** (q + 1) <= target: q += 1
        h0, h1 = h1, q * h1 + h0; k0, k1 = k1, q * k1 + k0
        out.append((h1, k1))
        base, target = target / base ** q, base
        if base == 1: break
    return out
for A, k in convergents(13):
    D = abs(2**A - 3**k)
    loss = A - math.log2(D)
    print("A=%7d k=%7d  loss=%7.2f bits   13.3*log2(A)=%7.2f   abc(eps=1/2) allows A/3=%9.1f + 2^(2^102) bits"
          % (A, k, loss, 13.3*math.log2(A), A/3))
