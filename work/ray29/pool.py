#!/usr/bin/env python3
"""Fixed global helper list for ray 29: the ball of radius G around the two arms T(B), T(9B-1) in the helper graph at the
root class (all t >= 0), Interior and Direct tickets at the full original budget f(t) < 2^30 B(t) for every t >= 0.
Usage: pypy3 -I pool.py G OUT_PREFIX [MAXV]   -> OUT_PREFIX.helpers.tsv, OUT_PREFIX.labels.txt
Every helper is re-checked by Finder.check_helper (ticket class, Low form, budget) and its two ends recomputed."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import *
G, out = int(sys.argv[1]), sys.argv[2]
maxv = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
F = Finder(); X, Y = arms(0, 0)
seen = {X: 0, Y: 0}; frontier = [X, Y]; helpers = {}; t0 = time.time(); searched = 0
for gen in range(1, G + 1):
    nxt = []
    for vtx in frontier:
        if searched >= maxv: break
        searched += 1
        for f, d, side, idx in F.search(vtx[0], vtx[1], 0, 0):
            F.check_helper(f, d, idx, 0, 0)
            a = T(f, d)[:2]; b = T(9 * f - 1, 9 * d)[:2]
            assert (a if side == 0 else b) == vtx
            if (f, d) not in helpers: helpers[(f, d)] = (gen, idx, a, b)
            o = b if side == 0 else a
            if o not in seen: seen[o] = gen; nxt.append(o)
    sys.stderr.write('gen %d: searched %d vertices, helpers %d, new vertices %d, %.0fs\n' % (gen, searched, len(helpers), len(nxt), time.time() - t0)); sys.stderr.flush()
    frontier = nxt
with open(out + '.helpers.tsv', 'w') as fh:
    fh.write('# gen\tconstant\tslope\tkind\tticket\tT(f) const\tk\tT(9f-1) const\tk   (helper f = constant + slope*t, t >= 0)\n')
    for (f, d), (gen, idx, a, b) in sorted(helpers.items(), key=lambda z: (z[1][0], z[0])):
        fh.write('%d\t%d\t%d\t%s\t%s\t%d\t%d\t%d\t%d\n' % (gen, f, d, F.cat[idx][0], F.cat[idx][1], a[0], a[1], b[0], b[1]))
par = {}
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for r in (X, Y): par[r] = r
for (f, d), (gen, idx, a, b) in helpers.items():
    par.setdefault(a, a); par.setdefault(b, b); par[find(a)] = find(b)
order = [find(X), find(Y)]
if order[0] == order[1]: sys.exit('arms already joined at the root')
for x in par:
    if find(x) not in order: order.append(find(x))
num = {r: i for i, r in enumerate(order)}
with open(out + '.labels.txt', 'w') as fh:
    fh.write('%d %d\n' % (len(par), len(order)))
    for x in par: fh.write('%d %d %d\n' % (x[0], x[1], num[find(x)]))
sys.stderr.write('helpers %d labels %d comps %d\n' % (len(helpers), len(par), len(order)))
