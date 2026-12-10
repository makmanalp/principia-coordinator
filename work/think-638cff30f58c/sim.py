import random, sys, math
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from chain2 import step, rho
random.seed(11)
# (a) excursion drift: from arrival state (1, r0), run to next arrival at e=1 (odd step landing on 1)
s = 0.5
for p0 in (1, 31, 301, 3001, 30001):
    tot = 0; done = 0; cap = 0
    for it in range(1500):
        e, r = 1, Fr(p0, 3); ok = False
        for t in range(3000):
            e2, r2, kind, M = step(e, r, random.getrandbits(1)); e, r = e2, r2
            if (e, r) == (0, 0): break
            if kind != 'E' and e == 1: ok = True; break
        if ok: tot += float(rho(e, r))**s; done += 1
        else: cap += 1
    print('p0', p0, 'rho0^s %.2f' % ((p0/3)**s), 'mean rho_T^s over finished %.3f' % (tot/done), 'finished', done, 'absorbed/capped', cap)
# (b) single k=7: non-absorption by real time L vs the walk bound P(-6 <= S_L < 6)
def walk(L, m=6):
    # exact P(-m <= S_L < m)
    from math import comb
    return sum(comb(L, (L+j)//2) for j in range(-m, m) if (L+j) % 2 == 0) / 2**L
N = 600; Ls = [500, 2000, 8000]; alive = {L: 0 for L in Ls}
for it in range(N):
    e, r = 7, Fr(0); T = None
    for t in range(1, Ls[-1]+1):
        e, r, _, _ = step(e, r, random.getrandbits(1))
        if (e, r) == (0, 0): T = t; break
    for L in Ls:
        if T is None or T > L: alive[L] += 1
for L in Ls: print('k=7 L', L, 'not absorbed %.3f' % (alive[L]/N), 'walk lower bound %.3f' % walk(L))
