#!/usr/bin/env python3
"""pool TSV -> labels.txt for forest.c, after an independent Fit check of every helper for the target (A, S).
Usage: python3 -I mklabels.py A S POOL OUT.labels.txt [maxbits]     (maxbits: drop helpers with a normal-form constant >= 2^maxbits)
Helpers failing Fit for (A, S) are DROPPED and counted by reason; a receipt not in our catalogue copy is fatal."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
A, S, pool, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
maxbits = int(sys.argv[5]) if len(sys.argv) > 5 else None
cat = catalogue()
keep = []; why = {}; seen = set()
for X, Y, cls, rec in read_pool(pool):
    assert cls in cat, ('class not in our catalogue copy', cls, rec)
    r = fit(A, S, X, Y, cls)
    if not r and maxbits and (T(X, Y)[0] >= 2**maxbits or T(9 * X - 1, 9 * Y)[0] >= 2**maxbits): r = 'maxbits'
    if not r and (X, Y) in seen: r = 'duplicate'
    if r: why[r] = why.get(r, 0) + 1; continue
    seen.add((X, Y)); keep.append((X, Y))
L, nc, idx = labels(A, S, keep)
if L is None: sys.exit('arms already joined at depth 0')
with open(out, 'w') as f:
    f.write('%d %d\n' % (len(L), nc))
    for a, k, c in L: f.write('%d %d %d\n' % (a, k, c))
print('A %d S %d pool %s: helpers kept %d, dropped %s; labels %d comps %d; R1 %d; max k %d; max bits %d' % (
    A, S, os.path.basename(pool), len(keep), why or 'none', len(L), nc, next(i for i, x in enumerate(L) if x[2] == 1),
    max(k for a, k, c in L), max(a.bit_length() for a, k, c in L)))
