#!/usr/bin/env python3
"""R_d table for a fixed global helper list on ray 29.  Stdlib.
Usage: python3 -I rd.py LIMIT OUT_PREFIX helperfile...   (tsv files of pool.py / shallow.py; none = no helpers)
Re-checks every helper as a form valid for all t >= 0, writes OUT.labels.txt, runs ./mycheck LIMIT, prints R_d and
writes OUT.rd.tsv and OUT.classes.tsv (depth, residue, modulus, status)."""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import *
limit, out, files = int(sys.argv[1]), sys.argv[2], sys.argv[3:]
F = Finder(); name = {c[1]: i for i, c in enumerate(F.cat)}
helpers = {}
for fn in files:
    for line in open(fn):
        if line.startswith('#'): continue
        w = line.split('\t')
        if fn.endswith('helpers.tsv'): f, d, nm = int(w[1]), int(w[2]), w[4].strip()
        else: f, d, nm = int(w[3]), int(w[4]), w[6].strip()
        F.check_helper(f, d, name[nm], 0, 0); helpers[(f, d)] = nm
X, Y = arms(0, 0); par = {X: X, Y: Y}
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for f, d in helpers:
    a = T(f, d)[:2]; b = T(9 * f - 1, 9 * d)[:2]
    par.setdefault(a, a); par.setdefault(b, b); par[find(a)] = find(b)
order = [find(X), find(Y)]; assert order[0] != order[1]
for x in par:
    if find(x) not in order: order.append(find(x))
num = {r: i for i, r in enumerate(order)}
with open(out + '.labels.txt', 'w') as fh:
    fh.write('%d %d\n' % (len(par), len(order)))
    for x in par: fh.write('%d %d %d\n' % (x[0], x[1], num[find(x)]))
print('helpers %d (all premises re-checked for all t >= 0), labels %d, components %d' % (len(helpers), len(par), len(order)))
env = dict(os.environ, LEAVES=out + '.leaves.txt', OPEN=out + '.open.txt')
r = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'mycheck'), str(limit)], stdin=open(out + '.labels.txt'), capture_output=True, text=True, env=env)
print(r.stdout.strip())
leaves = [tuple(map(int, l.split())) for l in open(out + '.leaves.txt')]
hist = [0] * (limit + 1)
for res, d in leaves: hist[d] += 1
# landed Lean classes (Row314Ray29Starts.Covered, Row314Ray29Pivots.Covered without Deep): residue, depth
LEAN = [(21, 9), (1529, 11), (373, 11), (5782158, 24), (3462754, 22), (30058974, 28)]
def under(res, d, lst): return any(dd <= d and res % 2**dd == rr for rr, dd in lst)
with open(out + '.rd.tsv', 'w') as fh:
    fh.write('# depth d\tnew closed classes at d\tR_d (open mod 2^d, this list)\tR_d/2^d\tR_d also removing the landed Lean classes\n')
    R = 1; RL = 1
    leafset = {}
    for res, d in leaves: leafset.setdefault(d, []).append(res)
    extra = 0   # mass of Lean classes not under one of our leaves, in units of 2^-d
    for d in range(limit + 1):
        if d: R *= 2
        R -= hist[d]
        lean_open = sum(2**(d - dd) for rr, dd in LEAN if dd <= d and not under(rr, dd, leaves))
        fh.write('%d\t%d\t%d\t%.6f\t%d\n' % (d, hist[d], R, R / 2**d, R - lean_open))
        print('d=%2d new closed %7d  R_d %9d  R_d/2^d %.6f  with Lean classes removed %9d' % (d, hist[d], R, R / 2**d, R - lean_open))
dmax = 12
with open(out + '.classes.tsv', 'w') as fh:
    fh.write('# depth\tresidue\tmodulus\tstatus   (t = residue mod modulus; closed = arms joined at this depth by the fixed list; open rows listed for depth <= %d, deeper open classes are the complement of the closed rows)\n' % dmax)
    for res, d in sorted(leaves, key=lambda z: (z[1], z[0])): fh.write('%d\t%d\t%d\tclosed\n' % (d, res, 2**d))
    for rr, dd in LEAN: fh.write('%d\t%d\t%d\tclosed_lean_landed%s\n' % (dd, rr, 2**dd, '' if not under(rr, dd, leaves) else '_and_by_list'))
    for d in range(dmax + 1):
        for res in range(2**d):
            if not under(res, d, leaves): fh.write('%d\t%d\t%d\topen\n' % (d, res, 2**d))
