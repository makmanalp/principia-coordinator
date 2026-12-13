#!/usr/bin/env python3
"""Recall / precision of the re-centred pool against DoC's essential helpers E1 (exact (X, Y) key).
Usage: python3 -I measure.py E1_l9.json transported_l9.tsv recentred_l9.tsv"""
import sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common9 import *
from collections import Counter
E = json.load(open(sys.argv[1]))
T = [l.split('\t') for l in open(sys.argv[2])]
R = [l.rstrip('\n').split('\t') for l in open(sys.argv[3]) if not l.startswith('#')]
GEN, RULEP, RULEP_REC = 844243, 102071, 0.640
exy = {(e['X'], e['Y']) for e in E}
cent = {(e['X'], e['Y']) for e in E if centred(e['X'], e['Y'])}
def tkeys(X, Y): return {(h, round(delta(X, Y, h)), Y) for h in (0, 1)}
tk = set(); tY = set()
for r in T:
    X, Y = int(r[0]), int(r[1]); tk |= tkeys(X, Y); tY.add(Y)
shape = {(e['X'], e['Y']) for e in E if tkeys(e['X'], e['Y']) & tk}
sameY = {(e['X'], e['Y']) for e in E if e['Y'] in tY}
txy = {(int(r[0]), int(r[1])) for r in T}
print('E1 %d (centred %d); exact in transported 4023: %d; shape matches (h, round delta_h, Y): %d; same Y: %d' % (
    len(exy), len(cent), len(exy & txy), len(shape), len(sameY)))
def report(name, pool):
    hit = pool & exy
    exp = len(pool) * len(exy) / GEN
    print('%-28s size %7d  hits %5d  recall %.3f  (shape %4d/%d = %.3f, sameY %4d/%d)  precision %.4f  lift vs random-gen %.1f' % (
        name, len(pool), len(hit), len(hit) / len(exy), len(hit & shape), len(shape), len(hit & shape) / len(shape),
        len(hit & sameY), len(sameY), len(hit) / max(1, len(pool)), len(hit) / exp if exp else 0))
    return hit
rk = {'near': 0, 'adj': 1, 'far': 2}
pools = {}
for r in R:
    pools.setdefault(rk[r[2]], set()).add((int(r[0]), int(r[1])))
p0 = pools[0]; p1 = p0 | pools[1]; p2 = p1 | pools[2]
report('transported 4023 (as is)', txy)
h0 = report('re-centred near', p0)
h1 = report('re-centred near+adj', p1)
h2 = report('re-centred whole window', p2)
report('near + transported', p0 | txy)
print('reference: random equal-size subset of the gen pool has expected recall size/%d; DoC rule P: size %d (%.1f%% of gen), recall %.3f, precision %.4f' % (
    GEN, RULEP, 100 * RULEP / GEN, RULEP_REC, RULEP_REC * len(exy) / RULEP))
# misses inside sameY: why?
mis = [e for e in E if e['Y'] in tY and (e['X'], e['Y']) not in p2]
print('sameY E1 not hit by the whole-window pool: %d; centred among them: %d' % (len(mis), sum(1 for e in mis if centred(e['X'], e['Y']))))
# per-Y view: for E1 helpers with Y in the transported set, does the class modulus agree with ours?
tcls = {}
for r in T: tcls.setdefault(int(r[1]), set()).add((int(r[4]) % int(r[5]), int(r[5])))
c = Counter()
for e in mis:
    a, M = e['cls']; ours = tcls[e['Y']]
    c['same class' if (a % M, M) in ours else ('same modulus' if any(m == M for _, m in ours) else 'other class')] += 1
print('  their catalogue class vs ours at the same Y:', dict(c))
# random control inside our own construction: same size as 'near', drawn from the whole-window pool
random.seed(1); allp = sorted(p2)
rs = [len(set(random.sample(allp, len(p0))) & exy) for _ in range(20)]
print('control: random %d-subsets of the whole-window pool: hits min %d mean %.1f max %d' % (len(p0), min(rs), sum(rs) / len(rs), max(rs)))
