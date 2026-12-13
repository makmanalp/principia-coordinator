#!/usr/bin/env python3
"""Exact replay of the type-M leaves of single.c: Merged B' (OriginalPaidRayResidual.Merged: T^t B' = T^t (9B'-1) for one t).
Usage: python3 -I verify_m.py LEAVES CLASSES e [samples]   (Cannoli3, stdlib)"""
import sys, random
L, C, e = sys.argv[1], sys.argv[2], int(sys.argv[3]); NS = int(sys.argv[4]) if len(sys.argv) > 4 else 2
B0 = 27023769890578
cl = [tuple(map(int, l.split()[:2])) for l in open(C) if l.strip() and not l.startswith('#')]
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
rng = random.Random(5); ok = bad = 0; tmax = 0
for l in open(L):
    r, d, t, i = l.split(); r, d = int(r), int(d)
    if t != 'M': continue
    for c, b in cl:
        if (r - c) % 2**min(d, b): continue
        m = max(d, b); n0 = r if d >= b else c
        for k in [0] + [rng.randrange(1, 2**40) for _ in range(NS - 1)]:
            n = n0 + 2**m * k; x = B0 + 2**30 * 3**8 * e + 2**30 * 3**9 * n; y = 9 * x - 1; s = 0
            while x != y and s < 400: x, y, s = T(x), T(y), s + 1
            if x == y: ok += 1; tmax = max(tmax, s)
            else: bad += 1
print('Merged checks: ok %d, failed %d, largest t %d' % (ok, bad, tmax))
