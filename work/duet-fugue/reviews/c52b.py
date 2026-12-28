"""Checks for n-52bcd949f2 (own stdlib code)."""
from math import log2
from fractions import Fraction as Fr
eps = Fr(1, 10**8)
print('upper', float(Fr(95, 100) + 22*2048*24*eps + Fr(38, 2048) + 266*eps), 'lower', float(1 - Fr(1, 2048) - 22*eps))
print('binomial exponent', log2(2.7) - log2(1.7)/log2(3))
print('3^6309 < 2^10000', 3**6309 < 2**10000)
print('2.7^10000 < 2^9500 * 1.7^6309', 27**10000 < 2**9500 * 17**6309 * 10**3691)
def nu(y): return (y & -y).bit_length() - 1
def T(y): return (3*y + 1)//2 if y & 1 else y//2
cnt = bad = 0
for x in range(1, 2048, 2):
    for u in range(2, x//2 + 1, 2):
        cnt += 1
        l = nu(u)
        cols = [x + j*u for j in range(4)]
        A = x
        par = []
        for step in range(l):
            ps = [c & 1 for c in cols]
            if len(set(ps)) != 1: bad += 1; break
            if ps[0] == 1: A = max(A, cols[0])
            cols = [T(c) for c in cols]
        z = cols
        st = z[1] - z[0]
        if not (st % 2 == 1 and all(z[j+1] - z[j] == st for j in range(3))): bad += 1; continue
        e = 1 if z[1] % 2 == 0 else 2
        w = [3*zz + (1 << nu(zz)) for zz in z]
        C = w[e-1] - 2*w[e] + w[e+1]
        if not (C <= -2 and 8*A*(-C) >= w[e]): bad += 1
print('splits', cnt, 'failures', bad)
