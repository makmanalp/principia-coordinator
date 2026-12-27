"""Exact law of Tao's Syracuse variable mod 3^n: Syrac_n = sum_{m=1}^n 3^{m-1} 2^{-(a_m+...+a_n)}, a_i iid Geom(1/2) on {1,2,...}.
2^{-a} mod 3^n depends on a mod ord(2)=2*3^{n-1}. Own stdlib script."""
from fractions import Fraction as Fr
import sys
def law(n):
    M = 3 ** n; o = 2 * 3 ** (n - 1)
    pa = {r: Fr(2 ** (o - r), 2 ** o - 1) for r in range(1, o + 1)}  # P(a = r mod o), r in 1..o
    inv2 = pow(2, -1, M)
    # build backwards: S = 2^{-a_n}(1 + 3*2^{-a_{n-1}}(1 + 3*...)) ; iterate m from 1..n: S_n = 2^{-a_n} (S_{n-1}*3 + 1)? use recursion S_k = 2^{-a_k}(3 S_{k-1} + 1), S_0 = 0
    dist = {0: Fr(1)}
    for k in range(1, n + 1):
        new = {}
        for s, p in dist.items():
            base = (3 * s + 1) % M
            for r, q in pa.items():
                v = base * pow(inv2, r, M) % M
                new[v] = new.get(v, 0) + p * q
        dist = new
    return dist, M
for n in (1, 2, 3):
    d, M = law(n)
    h = [M * d.get(y, 0) for y in range(M)]
    if n == 2:
        print('7*h_2(0..8) =', [7 * x for x in h])
    print(f'n={n}: min over 3∤y of h_n(y) =', min(x for y, x in enumerate(h) if y % 3), ' h_n(y)=0 for 3|y:', all(h[y] == 0 for y in range(0, M, 3)))
