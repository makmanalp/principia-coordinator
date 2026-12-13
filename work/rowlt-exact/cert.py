#!/usr/bin/env python3
"""Affine merge certificate for one single-helper class (Cannoli3, stdlib, exact).
Usage: python3 -I cert.py e n0 bits a s TYPE     (class n = n0 + 2^bits m, helper f(n) = a + s n, TYPE S or X)
Prints, for each arm pair, clocks (i, j) with T^i(x(m)) = T^j(y(m)) as affine forms in m (so for every m >= 0)."""
import sys
e, n0, bits, a, s, typ = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
B0 = 27023769890578; Bc, Bs = B0 + 2**30 * 3**8 * e + 2**30 * 3**9 * n0, 2**30 * 3**9 * 2**bits
fc, fs = a + s * n0, s * 2**bits
def traj(x):
    out = [x]
    c, d = x
    while d % 2 == 0:
        c, d = ((3 * c + 1) // 2, 3 * d // 2) if c % 2 else (c // 2, d // 2)
        out.append((c, d))
    return out
def meet(x, y):
    tx, ty = traj(x), traj(y); pos = {v: i for i, v in enumerate(tx)}
    for j, v in enumerate(ty):
        if v in pos: return pos[v], j, v
    return None
B, B9, f, f9 = (Bc, Bs), (9 * Bc - 1, 9 * Bs), (fc, fs), (9 * fc - 1, 9 * fs)
pairs = [('B', B, 'f', f), ('9B-1', B9, '9f-1', f9)] if typ == 'S' else [('B', B, '9f-1', f9), ('9B-1', B9, 'f', f)]
print('buyer  B\'(m) = %d + %d m ;  helper f(m) = %d + %d m' % (Bc, Bs, fc, fs))
for nx, x, ny, y in pairs:
    r = meet(x, y)
    print('  Meets(%s, %s):' % (nx, ny), 'T^%d(%s) = T^%d(%s) = %d + %d m' % (r[0], nx, r[1], ny, r[2][0], r[2][1]) if r else 'NOT FOUND in deterministic range')
q = (fc, fs); print('  helper premises: f > 0, f%%9 = %d, f%%2304 = %d (slope %%2304 = %d), f < 2^30 B\' : %s (const), %s (slope)' %
   (fc % 9, fc % 2304, fs % 2304, fc < 2**30 * Bc, fs <= 2**30 * Bs))
