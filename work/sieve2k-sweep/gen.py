#!/usr/bin/env python3
"""Large helper pool for a buyer family B(t) = A + S t: own implementation of the "parallel helper" generator
specified by DreamingOfClouds' factory (gen, dg = 0, umax = 99), written from the description, not from their code path.
Idea: a helper f(t) = X + Y t can only meet an arm vertex a + 3^k t (a = T-normal constant of B or 9B-1) on some 2-adic
class if X / Y is close to a / 3^k.  So for every catalogue class x mod y (start st), every smooth slope Y = y 2^u 3^w
(2304 | Y, Y <= 2^30 S) and every centre c in CENTRES, take the class members X = x mod lcm(y, 2304)-compatible that sit
just below and just above  Y (a - c) / 3^k, and keep those that pass Fit(A, S) (lib.fit).
Usage: python3 -I gen.py A S OUT.tsv [--centres 0,1,-1,-5,-17] [--near 0,1]
Output rows: X  Y  class_x  class_y  class_start  receipt."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
A, S, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
def opt(n, d): return [int(v) for v in sys.argv[sys.argv.index(n) + 1].split(',')] if n in sys.argv else d
CENTRES = opt('--centres', [0, 1, -1, -5, -17]); NEAR = opt('--near', [0, 1])
cat = catalogue()
SB, BB = ALLOW * S, ALLOW * A
smooth = sorted(2**u * 3**w for u in range(80) for w in range(40) if 2**u * 3**w <= SB)
def crt(r1, m1, r2, m2):
    g = gcd(m1, m2)
    if (r1 - r2) % g: return None
    l = m1 // g * m2
    return (r1 + m1 * (((r2 - r1) // g * pow(m1 // g, -1, m2 // g)) % (m2 // g))) % l, l
arms = [T(A, S), T(9 * A - 1, 9 * S)]
pool = {}
for cls in sorted(cat):
    x, y, st = cls
    c = crt(x, y, 2098, 2304)
    if c is None: continue
    R0, M = c
    for m in smooth:
        Y = y * m
        if Y > SB: break
        if Y % 2304: continue
        for a, k in arms:
            s3 = 3**k
            for ctr in CENTRES:
                q = (Y * (a - ctr) // s3 - R0) // M
                for o in NEAR:
                    X = R0 + M * (q + o)
                    if (X, Y) in pool: continue
                    if fit(A, S, X, Y, cls) == '': pool[(X, Y)] = cls
with open(out, 'w') as f:
    f.write('# helper pool for B(t) = %d + %d t; centres %s near %s; columns X Y class_x class_y class_start receipt\n' % (A, S, CENTRES, NEAR))
    for (X, Y), cls in sorted(pool.items()): f.write('%d\t%d\t%d\t%d\t%d\t%s\n' % (X, Y, cls[0], cls[1], cls[2], cat[cls]))
print('pool %d helpers for A %d S %d -> %s' % (len(pool), A, S, out))
