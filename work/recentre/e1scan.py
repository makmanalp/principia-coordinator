#!/usr/bin/env python3
"""Where do DoC's essential helpers sit inside their centring window?  Usage: python3 -I e1scan.py E1_l9.json transported_l9.tsv"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common9 import *
from collections import Counter
from math import floor
E = json.load(open(sys.argv[1]))
P = [l.split('\t') for l in open(sys.argv[2])]
pxy = {(int(r[0]), int(r[1])) for r in P}
print('E1', len(E), 'exact (X,Y) in our 4023:', sum((e['X'], e['Y']) in pxy for e in E))
pos = Counter(); kinds = Counter(); wid = Counter(); nc = Counter()
for e in E:
    X, Y = e['X'], e['Y']; a, M = e['cls']
    assert (X - a) % M == 0 and Y % M == 0
    c = centred(X, Y); nc[len(c)] += 1
    for h, d in c[:1]:
        ah, k = ARMS[h]; xs = Fr(Y * (ah - d), 3**k)
        xf = a + floor((xs - a) / M) * M            # floor snap into the class
        i = (X - xf) // M
        pos[i if abs(i) < 4 else ('<-3' if i < 0 else '>3')] += 1
        w = Fr(2 * Y, 3**k * M)                    # window width in class steps
        wid[len(str(int(w)))] += 1
        kinds[(h, d)] += 1
print('number of centred (h,d) per E1 helper:', sorted(nc.items()))
print('first centred (h,d):', sorted(kinds.items()))
print('index of X in class steps from the floor snap of X*(h,d):', sorted(pos.items(), key=str))
print('window width in class steps, #digits:', sorted(wid.items()))
# best template: min over the 10 (h,d) of |X - X*(h,d)| in class steps
def best(X, Y, M):
    r = []
    for h in (0, 1):
        ah, k = ARMS[h]
        for d in DS:
            r.append((abs(X - Fr(Y * (ah - d), 3**k)) / M, h, d))
    return min(r)
bins = [Fr(1, 2), 1, 2, 4, 16, 10**9]
def hist(rows):
    c = Counter()
    for X, Y, M in rows:
        q = best(X, Y, M)[0]; c[next(str(b) for b in bins if q <= b)] += 1
    return [(str(b), c[str(b)]) for b in bins]
print('E1: min |X - X*| / class modulus, cumulative bins <=:', hist([(e['X'], e['Y'], e['cls'][1]) for e in E]))
print('ours: same:', hist([(int(r[0]), int(r[1]), int(r[5])) for r in P]))
# do the class moduli agree on the 166?
cm = {(int(r[0]), int(r[1])): (int(r[4]), int(r[5])) for r in P}
print('166: same catalogue class:', Counter(tuple(e['cls']) == cm[(e['X'], e['Y'])] for e in E if (e['X'], e['Y']) in cm))
print('E1 kinds:', Counter(e['kind'] for e in E), ' rec prefixes:', Counter(e['rec'].split(':')[0] for e in E))
