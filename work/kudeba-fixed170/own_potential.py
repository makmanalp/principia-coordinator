#!/usr/bin/env python3
"""Our own exact potential at mu=3641/2500 (z = least fixed point >= 1 of z = max(1, max_k e z / mu^2)),
exact Fractions, plus the exact 3-cycle obstruction mu^6 >= e(5,0,24) e(0,24,5) e(24,5,0).
usage: python3 -I own_potential.py <canonical PairPotentialGrowth.lean> <his Native170GrowthFree.lean> <canonical Paper206Prefix.lean>"""
import re, sys, math
from fractions import Fraction as Fr
txt = open(sys.argv[1], encoding='utf-8').read(); cw = txt[txt.index('namespace CollatzConjecture.Cap169PairWeights'):]
def arr1(t, name):
    return [int(x) for x in re.findall(r'\d+', re.search(r'def ' + name + r' : Array ℕ := #\[(.*?)\]', t, re.S).group(1))]
src = arr1(cw, 'sourceTable'); lev = arr1(cw, 'levelTable')
cut = [[int(x) for x in re.findall(r'\d+', r)] for r in
       re.search(r'def cutTable : Array \(Array ℕ\) := #\[(.*?)\]\]', cw, re.S).group(1).split('],')]
E = [[[Fr(min(src[i] * src[j], lev[(cut[i][j] >> (4 * k)) % 16]), 400000000) for k in range(32)] for j in range(32)] for i in range(32)]
R = range(32)
cyc = E[5][0][24] * E[0][24][5] * E[24][5][0]
print('3-cycle (5,0,24) product =', cyc, '~', float(cyc), '; mu_crit >= prod^(1/6) = %.10f' % (float(cyc) ** (1 / 6)))
print('  (3641/2500)^6 >= product exactly:', Fr(3641, 2500)**6 >= cyc, ' ratio %.8f' % float(cyc / Fr(3641, 2500)**6))
def potential(mu):
    mu2 = mu * mu; z = [[Fr(1)] * 32 for _ in R]
    for it in range(200):
        nz = [[max(Fr(1), max(E[i][j][k] * z[j][k] for k in R) / mu2) for j in R] for i in R]
        if nz == z: return z, it
        z = nz
    return None, it
for mu in (Fr(3641, 2500), Fr(14563, 10000), Fr(145622, 100000)):
    z, it = potential(mu)
    if z is None: print('mu=%s: no fixed point within 200 iterations' % float(mu)); continue
    ok = all(E[i][j][k] * z[j][k] <= mu * mu * z[i][j] for i in R for j in R for k in R)
    sp = max(map(max, z)) / min(map(min, z)); th = Fr(317, 200)
    Cmin = float(th) * math.sqrt(sp) / float(mu); Dmin = Cmin * float(th) / float(mu)
    print('mu=%.6f: exact potential after %d iterations, all 32768 inequalities exact: %s, spread=%.9f, least C=%.6f, least D=%.6f'
          % (float(mu), it, ok, float(sp), Cmin, Dmin))
