#!/usr/bin/env python3
"""Recall of pools against DoC's E1 (4,408 essentials) and the 105 P helpers absent from near (diff_P_vs_near.tsv), exact (X,Y).
DoC's files are read as data only (github.com/DreamingOfClouds/collatz-ray40-witness, line9-essentials @ 283b053).
Usage: python3 -I recall.py E1_l9.json diff_P_vs_near.tsv recat_l9.tsv.gz low.tsv bsl.tsv"""
import sys, json, gzip
from collections import Counter
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
E = {(e['X'], e['Y']) for e in json.load(open(sys.argv[1]))}
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[2])][1:]
P = {(int(r[0]), int(r[1])) for r in rows}
miss = {(int(r[0]), int(r[1])) for r in rows if r[9] == '0'}
def load(f):
    o = {}
    for l in (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)):
        if l.startswith('#'): continue
        r = l.split('\t'); o.setdefault(r[2], set()).add((int(r[0]), int(r[1])))
    return o
B, L, S = load(sys.argv[3]), load(sys.argv[4]), load(sys.argv[5])
L4 = {k: {xy for xy in v if v3(xy[1]) == 4} for k, v in L.items()}
pools = [('B near (n-4ce0013262)', B['near']), ('B near+adj', B['near'] | B['adj']),
         ('low near', L['near']), ('low near+adj', L['near'] | L['adj']),
         ("B' = B near + low near", B['near'] | L['near']), ("B'4 = B near + low near v3=4", B['near'] | L4['near']),
         ("B'+adj = B near+adj + low near+adj", B['near'] | B['adj'] | L['near'] | L['adj']),
         ('bsl near (B slopes, no window)', S['near']), ("B'' = B' + bsl near", B['near'] | L['near'] | S['near']),
         ("B''+adj", B['near'] | B['adj'] | L['near'] | L['adj'] | S['near'] | S['adj'])]
print('E1 %d, P used %d, P absent from near %d (v3 of absent: %s)' % (len(E), len(P), len(miss), sorted(Counter(v3(y) for x, y in miss).items())))
print('| pool | size | E1 hits | E1 recall | P-used hits /%d | P-absent hits /%d |' % (len(P), len(miss)))
for n, p in pools:
    print('| %s | %d | %d | %.3f | %d | %d |' % (n, len(p), len(p & E), len(p & E) / len(E), len(p & P), len(p & miss)))
lowmiss = {xy for xy in miss if v3(xy[1]) <= 4}
lw = L['near'] | L['adj']
print('absent low-v3 (%d): in low near %d, in low near+adj %d; Y in low slope set %d' % (len(lowmiss), len(lowmiss & L['near']), len(lowmiss & lw),
      sum(1 for x, y in lowmiss if y in {yy for _, yy in lw})))
for x, y in sorted(lowmiss - lw)[:12]: print('  not hit:', x, y, 'v3', v3(y))
