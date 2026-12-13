#!/usr/bin/env python3
"""Independent lower-bound check (Python big ints, no relay.c): at the given leaves, ALL helpers of pool B' with exact weight
w < TAU (w = sup over the leaf of f/B) plus label coincidences do NOT join the arms, while the arms are joined with no helper
at the helper-free leaves.  Usage: python3 -I optcheck.py POOL perleaf_exact.tsv TAU_NUM TAU_DEN r:d [r:d ...] | --free"""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'recentre2'))
from common9 import T, ARMS, A9, S9
H = [tuple(map(int, l.split('\t')[:2])) for l in open(sys.argv[1]) if not l.startswith('#')]
def w(X, Y, r): return Fr(X + Y * r, A9 + S9 * r) if X * S9 > Y * A9 else Fr(Y, S9)
def joined(r, d, hs):
    labs = {ARMS[0]: 0, ARMS[1]: 1}; edges = []
    for X, Y in hs:
        u, v = T(X, Y), T(9 * X - 1, 9 * Y)
        for L in (u, v): labs.setdefault(L, len(labs))
        edges.append((labs[u], labs[v]))
    cur = list(labs)
    for j in range(d):
        b = (r >> j) & 1; nx = []
        for a, k in cur:
            if b: a += 3 ** k
            if a & 1: a, k = 3 * a + 1, k + 1
            nx.append((a >> 1, k))
        cur = nx
    par = list(range(len(cur)))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    first = {}
    for i, L in enumerate(cur):
        if L in first: par[find(i)] = find(first[L])
        else: first[L] = i
    for u, v in edges: par[find(u)] = find(v)
    return find(0) == find(1)
if sys.argv[3] == '--free':
    rows = [l.split('\t') for l in open(sys.argv[2]) if l[0].isdigit()]
    free = [(int(r[0]), int(r[1])) for r in rows if r[2] == '-']
    print('helper-free leaves %d, joined with no helper: %d' % (len(free), sum(joined(r, d, []) for r, d in free)))
    sys.exit()
tau = Fr(int(sys.argv[3]), int(sys.argv[4]))
for rd in sys.argv[5:]:
    r, d = map(int, rd.split(':'))
    hs = [(X, Y) for X, Y in H if w(X, Y, r) < tau]
    print('leaf %d mod 2^%d: helpers with w < %s: %d; arms joined: %s' % (r, d, tau, len(hs), joined(r, d, hs)))
