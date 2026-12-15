#!/usr/bin/env python3
"""Independent recomputation for the pair-potential: critical rate of the canonical Cap169PairWeights edges.
Pair digraph: node (i,j), arc (i,j)->(j,k) with factor e(i,j,k)=edgeNumerator/4e8.
A positive potential w with e(i,j,k) w(j,k) <= mu^2 w(i,j) exists iff mu^2 >= lambda* (max cycle geometric mean).
Lower bound: exact product of an explicit cycle.  Upper bound: exact max ratio for an explicit float potential.
Then builds OUR OWN potential at mu=3641/2500 and reports its spread and the implied C, D.
usage: python3 -I critical_rate.py <canonical PairPotentialGrowth.lean>
"""
import re, sys, math
from fractions import Fraction as Fr
txt = open(sys.argv[1], encoding='utf-8').read()
cw = txt[txt.index('namespace CollatzConjecture.Cap169PairWeights'):]
def arr1(name):
    return [int(x) for x in re.findall(r'\d+', re.search(r'def ' + name + r' : Array ℕ := #\[(.*?)\]', cw, re.S).group(1))]
src = arr1('sourceTable'); lev = arr1('levelTable')
cut = [[int(x) for x in re.findall(r'\d+', r)] for r in
       re.search(r'def cutTable : Array \(Array ℕ\) := #\[(.*?)\]\]', cw, re.S).group(1).split('],')]
EN = [[[min(src[i] * src[j], lev[(cut[i][j] >> (4 * k)) % 16]) for k in range(32)] for j in range(32)] for i in range(32)]
N = 32
# max-times power iteration with normalisation -> lambda*, eigvector
x = [[1.0] * N for _ in range(N)]
lam = None
for it in range(3000):
    y = [[max(EN[i][j][k] / 4e8 * x[j][k] for k in range(N)) for j in range(N)] for i in range(N)]
    m = max(map(max, y))
    lam_new = m / max(map(max, x))
    x = [[v / m for v in r] for r in y]
    if it > 50 and lam is not None and abs(lam_new - lam) < 1e-15: break
    lam = lam_new
# upper bound: exact max ratio e*x(j,k)/x(i,j) for this float potential
ub = Fr(0)
for i in range(N):
    for j in range(N):
        xij = Fr(x[i][j])
        for k in range(N):
            r = Fr(EN[i][j][k], 400000000) * Fr(x[j][k]) / xij
            if r > ub: ub = r
# lower bound: follow argmax policy from each node, find a cycle, take its exact geometric mean
pol = {(i, j): max(range(N), key=lambda k: EN[i][j][k] / 4e8 * x[j][k]) for i in range(N) for j in range(N)}
best = (0.0, None)
for start in pol:
    seen = {}; node = start; path = []
    while node not in seen:
        seen[node] = len(path); path.append(node); node = (node[1], pol[node])
    cyc = path[seen[node]:]
    prod = Fr(1)
    for (i, j) in cyc:
        prod *= Fr(EN[i][j][pol[(i, j)]], 400000000)
    gm = float(prod) ** (1 / len(cyc))
    if gm > best[0]: best = (gm, cyc, prod)
gm, cyc, prod = best
L = len(cyc)
print('power iteration lambda* ~ %.12f  -> mu_crit ~ %.10f' % (lam, math.sqrt(lam)))
print('RIGOROUS: lambda* <= %.12f (exact max ratio of float potential) -> mu_crit <= %.10f' % (float(ub), math.sqrt(float(ub))))
print('RIGOROUS: cycle of length %d with exact product^(1/L) = %.12f -> mu_crit >= %.10f' % (L, gm, math.sqrt(gm)))
print('  cycle states:', [c[0] for c in cyc])
# is 3641/2500 provably >= mu_crit? (mu^2 >= ub)
print('mu=3641/2500 squared >= rigorous ub:', Fr(3641, 2500)**2 >= ub, ' gap mu - mu_crit_ub = %.3e' % (3641/2500 - math.sqrt(float(ub))))
# our own potential at mu=3641/2500: z = sup_n (A/mu^2)^n 1 (finite since mu^2 > lambda*), as exact-enough floats
mu2 = (3641 / 2500) ** 2
z = [[1.0] * N for _ in range(N)]
for it in range(20000):
    nz = [[max(1.0, max(EN[i][j][k] / 4e8 * z[j][k] for k in range(N)) / mu2) for j in range(N)] for i in range(N)]
    if nz == z: break
    z = nz
spread = max(map(max, z)) / min(map(min, z))
# exact verification of our potential (rounded to integers after scaling, rounding UP the larger side is not needed: check exactly)
viol = 0; worst = Fr(0)
for i in range(N):
    for j in range(N):
        for k in range(N):
            r = Fr(EN[i][j][k], 400000000) * Fr(z[j][k]) / (Fr(3641, 2500)**2 * Fr(z[i][j]))
            worst = max(worst, r)
            if r > 1: viol += 1
th = 317 / 200; m = 3641 / 2500
print('OUR potential at mu=3641/2500: iterations %d, exact violations %d, tightest %.9f, spread zhi/zlo = %.9f (his 1.229522000692)'
      % (it, viol, float(worst), spread))
print('  implied least C = theta*sqrt(spread)/mu = %.6f ; least D = C*theta/mu = %.6f' % (th * math.sqrt(spread) / m, th * th * math.sqrt(spread) / m / m))
