#!/usr/bin/env python3
"""R_d table from mycheck LEAVES (and OPEN) files of one or more runs (cylinder runs: shallow leaves deduped by (res mod 2^d, d)).
R_d = open (non-leaf) nodes at depth d = 2^d - (classes at depth d inside leaves of depth <= d), for the whole tree Z_2.
Usage: python3 -I rd.py LIMIT leaves1.txt [leaves2.txt ...] [--open open1.txt ...]"""
import sys
lim = int(sys.argv[1]); a = sys.argv[2:]
lf = a[:a.index('--open')] if '--open' in a else a; of = a[a.index('--open') + 1:] if '--open' in a else []
L = set()
for f in lf:
    for l in open(f):
        r, d = map(int, l.split()); L.add((r & ((1 << d) - 1), d))
hist = {}
for r, d in L: hist[d] = hist.get(d, 0) + 1
cov = 0; print('| d | leaves at d | R_d (open nodes) | certified fraction |'); print('|---|---|---|---|')
for d in range(lim + 1):
    cov = 2 * cov + hist.get(d, 0)
    R = 2**d - cov
    if hist.get(d) or d in (8, 16, 24, 32, lim) or (R and d == lim):
        print('| %d | %d | %d | %.6f |' % (d, hist.get(d, 0), R, cov / 2**d))
    if R == 0: break
opn = set()
for f in of:
    for l in open(f): r, d = map(int, l.split()); opn.add((r, d))
print('leaves %d, deepest leaf %s, open at limit %d (from OPEN files), R_lim %d' % (len(L), max(d for _, d in L) if L else None, len(opn), 2**lim * 0 + (2**d - cov)))
if opn: print('open cylinders t mod 2^8:', sorted({r % 256 for r, _ in opn}))
