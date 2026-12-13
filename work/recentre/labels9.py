#!/usr/bin/env python3
"""Start labels for the merge checker (work/neighbour-rays/mycheck.c format) on line nine B = A9 + S9 m.
Usage: python3 -I labels9.py POOL.tsv [POOL2.tsv ...] [--rank R] > labels.txt   (rows 'X Y ...'; '#' skipped;
--rank R keeps rows whose column 3 rank is <= R, near=0 adj=1 far=2; rows without a rank column are always kept)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common9 import *
args = sys.argv[1:]; maxr = 9
if '--rank' in args: i = args.index('--rank'); maxr = int(args[i + 1]); del args[i:i + 2]
RK = {'near': 0, 'adj': 1, 'far': 2}
H = set()
for f in args:
    for l in open(f):
        if l.startswith('#'): continue
        r = l.split('\t')
        if len(r) > 2 and r[2] in RK and RK[r[2]] > maxr: continue
        H.add((int(r[0]), int(r[1])))
par = {}
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
roots = ARMS[:]
for r in roots: par.setdefault(r, r)
for X, Y in H:
    x, y = T(X, Y), T(9 * X - 1, 9 * Y)
    par.setdefault(x, x); par.setdefault(y, y); par[find(x)] = find(y)
order = [find(roots[0]), find(roots[1])]
if order[0] == order[1]: sys.exit('arms joined at depth 0')
num = {r: i for i, r in enumerate(order)}
for x in par:
    r = find(x)
    if r not in num: num[r] = len(order); order.append(r)
sys.stderr.write('helpers %d labels %d comps %d\n' % (len(H), len(par), len(order)))
print(len(par), len(order))
for x in par: print(x[0], x[1], num[find(x)])
