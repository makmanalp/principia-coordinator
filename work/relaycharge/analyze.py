#!/usr/bin/env python3
"""Exact analysis + independent replay of relay.c leaves output (Pandoro54).  Stdlib only.
For each leaf m = r mod 2^d of the line-nine tree (leaves_Bp40.txt) relay.c gives: the Kruskal bottleneck helper, a min-hop
path inside the bottleneck sublevel set ('minmax path') and a min-hop path using all helpers ('bfs path').
Here: (i) every path is replayed from scratch (labels of the arms and of the path helpers only, Python big ints, one shortcut
step per bit, equal labels merge): the arms must be joined at the leaf using only those helpers; (ii) weights are exact Fractions:
w(f; leaf) = sup_{m >= r, m = r mod 2^d} f/B; (iii) the minmax path max must equal the bottleneck weight.
Usage: python3 -I analyze.py ../recentre2/poolBp_l9.tsv perleaf.txt [OUT.tsv] > summary.txt"""
import sys, os
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'recentre2'))
from common9 import T, ARMS, A9, S9
H = [tuple(map(int, l.split('\t')[:2])) for l in open(sys.argv[1]) if not l.startswith('#')]
def w(e, r):
    X, Y = H[e]
    return Fr(X + Y * r, A9 + S9 * r) if X * S9 > Y * A9 else Fr(Y, S9)
def replay(path, r, d):
    labs = [ARMS[0], ARMS[1]]; edges = []
    for e in path:
        X, Y = H[e]; labs += [T(X, Y), T(9 * X - 1, 9 * Y)]; edges.append((len(labs) - 2, len(labs) - 1))
    cur = labs[:]
    for j in range(d):
        b = (r >> j) & 1; nx = []
        for a, k in cur:
            if b: a += 3 ** k
            if a & 1: a, k = 3 * a + 1, k + 1
            nx.append((a >> 1, k))
        cur = nx
    par = list(range(len(cur)))
    def find(x):
        while par[x] != x: x = par[x]
        return x
    first = {}
    for i, L in enumerate(cur):
        if L in first: par[find(i)] = find(first[L])
        else: first[L] = i
    for u, v in edges: par[find(u)] = find(v)
    return find(0) == find(1)
rows = []; bad = 0
for l in open(sys.argv[2]):
    head, p1, p2 = l.split('|'); r, d, bot = map(int, head.split())
    p1 = list(map(int, p1.split())); p2 = list(map(int, p2.split()))
    if bot < 0: rows.append((r, d, Fr(0), Fr(0), -1, [], [])); continue
    wb = w(bot, r); m1 = max(w(e, r) for e in p1); m2 = max(w(e, r) for e in p2)
    if m1 != wb: bad += 1; print('FAIL minmax path max != bottleneck', r, d)
    if not replay(p1, r, d): bad += 1; print('FAIL minmax path does not join', r, d)
    if not replay(p2, r, d): bad += 1; print('FAIL bfs path does not join', r, d)
    rows.append((r, d, wb, m2, bot, p1, p2))
print('leaves %d, replay failures %d, mass check %s' % (len(rows), bad, sum(Fr(1, 2 ** d) for r, d, *_ in rows) == 1))
def show(x): return '%s (~%.6g)' % (x, float(x))
for name, col in (('minmax (best path)', 2), ('bfs min-hop path', 3)):
    vals = [row[col] for row in rows]; mx = max(vals)
    print('\n== %s: sup c/B over the tree = %s' % (name, show(mx)))
    print('   leaves with sup c/B < 1 (pure size descent): %d; >= 1: %d' % (sum(v < 1 for v in vals), sum(v >= 1 for v in vals)))
    import math
    hist = Counter(math.floor(math.log2(float(v))) if v > 0 else None for v in vals)
    print('   histogram floor(log2 sup c/B): ' + ' '.join('%s:%d' % (k, hist[k]) for k in sorted(hist, key=lambda t: -999 if t is None else t)))
    if col == 2:
        att = [row for row in rows if row[2] == mx]
        print('   leaves attaining the max: %d' % len(att))
        for r, d, wb, m2, bot, p1, p2 in att[:20]:
            X, Y = H[bot]
            print('    leaf m = %d mod 2^%d: blocking helper #%d f = %d + %d m  (= (%d) + %d*2^%d t); B = (%d) + %d*2^%d t; path %s'
                  % (r, d, bot, X, Y, X + Y * r, Y, d, A9 + S9 * r, S9, d, p1))
        # top distinct bottleneck helpers
        c = Counter(row[4] for row in rows); top = sorted(set(row[4] for row in rows if row[4] >= 0), key=lambda e: -max(row[2] for row in rows if row[4] == e))
        print('   distinct bottleneck helpers: %d; top 10 by weight:' % len(c))
        for e in top[:10]:
            X, Y = H[e]; ws = [row[2] for row in rows if row[4] == e]
            print('    #%d X=%d Y=%d (Y/S9=%s) bottleneck at %d leaves, max weight %s' % (e, X, Y, Fr(Y, S9), len(ws), show(max(ws))))
print('\nrelay allowance 2^34 B + 1 vs needed max(B, 1 + max c): needed/B <= max(1, sup c/B + 1/A9).')
def w1(e, r):   # sup over the leaf of (1 + f)/B
    X, Y = H[e]
    return Fr(X + 1 + Y * r, A9 + S9 * r) if (X + 1) * S9 > Y * A9 else Fr(Y, S9)
def aff(e): X, Y = H[e]; return '%d+%d*m' % (X, Y)
with open(sys.argv[3] if len(sys.argv) > 3 else 'perleaf_exact.tsv', 'w') as f:
    f.write('# line nine B = %d + %d*m (n-047779b010); one row per leaf of the input tree (leaves_Bp40.txt or leaves_le2p28.txt); leaf = {m >= 0 : m = r mod 2^d}\n' % (A9, S9))
    f.write('# sup_c_over_B = sup over the leaf of max_{c in path} c/B (exact); sup_charge_over_B = sup over the leaf of max(B, 1 + max_c c)/B\n')
    f.write('# minmax path = path minimizing the max helper weight (Kruskal); bfs path = a fewest-helpers path (all of pool B prime)\n')
    f.write('r\td\tbottleneck_helper\tminmax_sup_c_over_B\tminmax_sup_charge_over_B\tminmax_path_helpers\tbfs_sup_c_over_B\tbfs_sup_charge_over_B\tbfs_path_helpers\n')
    for r, d, wb, m2, bot, p1, p2 in rows:
        ch1 = max([Fr(1)] + [w1(e, r) for e in p1]); ch2 = max([Fr(1)] + [w1(e, r) for e in p2])
        f.write('%d\t%d\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' % (r, d, aff(bot) if bot >= 0 else '-', wb, ch1, ';'.join(map(aff, p1)), m2, ch2, ';'.join(map(aff, p2))))
