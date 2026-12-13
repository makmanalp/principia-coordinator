#!/usr/bin/env python3
"""Cross-check pump cells against the address census (work/addrcensus/res, grammar G0 at V J): status of each cell
p w^m e (m = 0,1,2) whose depth is within the census's exact levels.  Usage: python3 -I census.py families_L18.tsv"""
import sys, os, gzip, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import cell, H1_FORCED
RES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'addrcensus', 'res')
A = {1: 82, 2: 658, 3: 4114, 4: 6418}; EXACT = {1: 17, 2: 15, 3: 15, 4: 14}
closed = {}; opened = {}
for k in A:
    closed[k] = {}
    for l in gzip.open('%s/r2%d.paid.tsv.gz' % (RES, k), 'rt'):
        if l[0] == '#': continue
        f = l.split('\t'); closed[k][(int(f[1]), int(f[2]))] = f[3].strip()
    opened[k] = set()
    for l in gzip.open('%s/r2%d.open.tsv.gz' % (RES, k), 'rt'):
        if l[0] == '#': continue
        f = l.split('\t'); opened[k].add((int(f[1]), int(f[2])))
def status(k, d, res):
    for dd in range(0, d + 1):
        s = closed[k].get((dd, res % (1 << dd)))
        if s: return s + ('' if dd == d else '-above')
    if d >= 12: assert (d, res) in opened[k], (k, d, res)
    return 'open'
def tup(s): return () if s == '-' else tuple(map(int, s))
tab = collections.Counter(); seen = set()
for l in open(sys.argv[1]):
    if l[0] == '#': continue
    f = l.rstrip('\n').split('\t'); kind, p, w, e, orient, gate = f[0], tup(f[2]), tup(f[3]), tup(f[4]), int(f[7]), f[14]
    for m in (0, 1, 2):
        word = H1_FORCED + p + w * m + e; n = len(word)
        if (kind, word) in seen: continue
        seen.add((kind, word))
        r, a, o = cell(word)
        if r % 576 % 64 != 18: continue
        # row and census class
        for k in A:
            if (r - A[k]) % (64 << k) == 0: break
        else: continue
        d = n - 6 - k
        if d < 0 or d > EXACT[k]: continue
        # B = A_k + 576*2^k*nn, B = r mod 2^n  ->  nn mod 2^d
        nn = ((r - A[k]) // (64 << k)) * pow(9, -1, 1 << max(d, 1)) % (1 << d) if d > 0 else 0
        st = status(k, d, nn)
        if kind == 'relay':
            # is the relay helper a caller on this cell (3-adic gate)?  recompute mod 81
            x = 26
            for b in word[6:]: x = (x * 41) % 81 if b == 0 else ((3 * x + 1) * 41) % 81
            ok = x % 9 == 1 if orient == 0 else x == 8
            kind2 = 'relay' if ok else 'relay(gate fails at this m)'
        else: kind2 = 'merge'
        tab[(kind2, st)] += 1
for key in sorted(tab): print('  %-30s %-14s %d' % (key[0], key[1], tab[key]))
