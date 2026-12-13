#!/usr/bin/env python3
"""Affine Merged certificate: smallest t with T^t(B'(m)) = T^t(9B'(m)-1) as affine forms in m, n = n0 + 2^bits m.
Usage: python3 -I cert_m.py e n0 bits   (Cannoli3, stdlib, exact)"""
import sys
e, n0, bits = map(int, sys.argv[1:4]); B0 = 27023769890578
x = (B0 + 2**30 * 3**8 * e + 2**30 * 3**9 * n0, 2**30 * 3**9 * 2**bits); y = (9 * x[0] - 1, 9 * x[1])
def T(f):
    c, d = f; assert d % 2 == 0
    return ((3 * c + 1) // 2, 3 * d // 2) if c % 2 else (c // 2, d // 2)
print("B'(m) = %d + %d m" % x); t = 0
while x != y:
    if x[1] % 2 or y[1] % 2: sys.exit('parity not determined at t = %d: no certificate on this class' % t)
    x, y, t = T(x), T(y), t + 1
print('T^%d(B\') = T^%d(9B\'-1) = %d + %d m' % (t, t, x[0], x[1]))
