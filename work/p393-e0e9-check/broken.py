"""Negative controls: the replay must reject (a) cuts of different arc counts,
(b) the wrong denominator, (c) a mutated multiplier in the translation."""

from __future__ import annotations

import sys
from fractions import Fraction

sys.path.insert(0, "<repo>/work/p393-e0e9-check")
from replay import bits_of, cyc_slice, find_cycles, translation

a, c = 3, 5
cyc = max(find_cycles(a, c, 500, 10**12), key=len)  # longest 3x+5 cycle found
b = bits_of(cyc)
n = len(b)
xs = [Fraction(y, c) for y in cyc]
print("cycle 3x+5 min", cyc[0], "N", n, "K", sum(b))
d = 3
arc = [sum(cyc_slice(b, i, d)) for i in range(n)]
# (a) two cuts with different arc counts
i, j = next((i, j) for i in range(n) for j in range(i + 1, n) if arc[i] != arc[j])
U, V = cyc_slice(b, i, j - i), cyc_slice(b, i + d, j - i)
print(f"(a) cuts {i},{j} arc {arc[i]},{arc[j]}: weights {sum(U)},{sum(V)} -> equal? {sum(U) == sum(V)}")
Di = xs[i + d] - xs[i]
Dj = xs[(j + d) % n] - xs[j]
k = sum(U)
lhs, rhs = 2 ** (j - i) * Dj, a**k * Di + (translation(V, a) - translation(U, a))
print(f"    recurrence with common 3^k holds? {lhs == rhs}")
# (b) wrong denominator: use Q instead of q where they differ
Q = xs[0].denominator
for dd in range(1, n):
    w = sum(cyc_slice(b, 0, dd))
    q = Q // __import__("math").gcd(Q, abs(2**dd - 3**w))
    if q != Q:
        diff = xs[dd] - xs[0]
        print(f"(b) d={dd} w={w}: true q={q}, Q={Q}, denominator of x_d-x_0 = {diff.denominator}")
        break
else:
    print("(b) q = Q for every d on this cycle (gcd(Q,2^d-3^w)=1)")
# (c) mutated multiplier 3 -> 3 in identity but translation computed with a=5
U = cyc_slice(b, 0, n // 2)
x0, xl = xs[0], xs[n // 2]
print(f"(c) 2^l x_l == 3^k x_0 + C_3(U)? {2 ** (n // 2) * xl == 3 ** sum(U) * x0 + translation(U, 3)}; "
      f"with C_5(U)? {2 ** (n // 2) * xl == 3 ** sum(U) * x0 + translation(U, 5)}")
