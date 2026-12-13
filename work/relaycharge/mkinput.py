#!/usr/bin/env python3
"""Input for relay.c: distinct start labels (arms first) and one edge per helper of pool B' (line nine).
Helper f = X + Y m (same m as B = A9 + S9 m) joins the labels T(X,Y) and T(9X-1,9Y).  Edge weight on a node m = r mod 2^d:
w = sup_{m >= r, m = r mod 2^d} f/B.  Since f/B is monotone in m, w = (X+Yr)/(A9+S9r) if X*S9 > Y*A9 ('dec'), else Y/S9 (limit).
Usage: python3 -I mkinput.py ../recentre2/poolBp_l9.tsv ../recentre2/lab_Bp.txt  -> labels.txt edges.txt"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'recentre2'))
from common9 import T, ARMS, A9, S9
H = [tuple(map(int, l.split('\t')[:2])) for l in open(sys.argv[1]) if not l.startswith('#')]
idx = {ARMS[0]: 0, ARMS[1]: 1}
def get(L):
    if L not in idx: idx[L] = len(idx)
    return idx[L]
E = []
for X, Y in H:
    u, v = get(T(X, Y)), get(T(9 * X - 1, 9 * Y))
    E.append((u, v, X, Y, int(X * S9 > Y * A9)))
ref = set()
with open(sys.argv[2]) as f:
    f.readline()
    for l in f: a, k, c = map(int, l.split()); ref.add((a, k))
assert ref == set(idx), 'label set differs from lab_Bp.txt'
with open('labels.txt', 'w') as f:
    f.write('%d\n' % len(idx))
    for (a, k), i in sorted(idx.items(), key=lambda t: t[1]): f.write('%d %d\n' % (a, k))
with open('edges.txt', 'w') as f:
    f.write('%d\n' % len(E))
    for e in E: f.write('%d %d %d %d %d\n' % e)
print('helpers', len(E), 'labels', len(idx), 'dec', sum(e[4] for e in E), 'self-loops', sum(e[0] == e[1] for e in E))
