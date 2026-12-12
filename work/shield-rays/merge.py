#!/usr/bin/env python3
"""(3b) Labels for the n-701f926494 checker (check.cc) on another buyer ray, with the ray-40 helpers transported as the
same affine functions of the buyer and kept only if they pass the first-level premises of replay.py.
Usage: python3 -I merge.py LEAN_DIR pool.b64 NAME [tags]  > labels.txt     (tags e.g. IR to keep only fully replayed tags)"""
import sys, os, math
sys.argv_keep = sys.argv[:]; name = sys.argv[3]; tags = sys.argv[4] if len(sys.argv) > 4 else 'IRPF'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import io, contextlib
sys.argv = sys.argv[:3]
with contextlib.redirect_stdout(io.StringIO()): import replay as rp
from fractions import Fraction as Fr
bp, sp = dict(rp.tests)[name]
def upper(f): a, s = f; return 9*a - 1, 9*s
def T(f):
    a, s = f
    assert a > 0 and s > 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a + 1, 3*s
        a //= 2; s //= 2
    return a, s
helpers = []
for a, s, tg, cat in rp.pool:
    if tg in tags and rp.first_fail(a, s, tg, cat, bp, sp).startswith('ok'):
        lam = Fr(s, rp.B1); helpers.append((int(a + lam * (bp - rp.B0)), int(lam * sp)))
B = (bp, sp); roots = [T(B), T(upper(B))]
links = [(T(h), T(upper(h))) for h in helpers]
groups = {}
for x, y in links: groups.setdefault(x, []).append(y); groups.setdefault(y, []).append(x)
for r in roots: groups.setdefault(r, [])
ids = {}; c = 0
for x in roots + list(groups):
    if x in ids: continue
    ids[x] = c; queue = [x]
    for y in queue:
        for z in groups[y]:
            if z not in ids: ids[z] = c; queue.append(z)
    c += 1
sys.stderr.write('%s: helpers kept %d, labels %d, components %d, roots already joined: %s\n' % (name, len(helpers), len(ids), c, ids[roots[0]] == ids[roots[1]]))
if ids[roots[0]] == ids[roots[1]]: sys.exit('roots joined at depth 0')
assert ids[roots[0]] == 0 and ids[roots[1]] == 1
print(len(ids), c)
for (a, s), i in ids.items():
    k = round(math.log(s, 3)); assert 3**k == s
    print(a, k, i)
