#!/usr/bin/env python3
"""Extras for the critic note (Dingus81, stdlib, exact): world examples replay, Green function, constant S, steering, SRW floor, DP."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import ISS, T, step, dp
from census import classify
from fractions import Fraction as F
from math import sqrt, comb
def Td(n, d): return n // 2 if n % 2 == 0 else (3 * n + d) // 2
def cyc(n, d):
    seen = []
    while n not in seen: seen.append(n); n = Td(n, d)
    return seen[seen.index(n):], len(seen)
print('== 1. world examples of n-26c184a97b (arms S, 9S-1 under T_d)')
for d, S in ((-1, 946), (5, 82)):
    a, b = cyc(S, d), cyc(9 * S - 1, d)
    print(' 3x%+d, S=%d: arm %d -> cycle %s; arm %d -> cycle %s; disjoint: %s; 9S-1-S*9 = -1, mod |d|: %d' % (d, S, S, sorted(a[0]), 9 * S - 1, sorted(b[0]), not set(a[0]) & set(b[0]), (-1) % abs(d)))
print('== 2. same licence progressions at negative t (T on negative integers = 3x-1 world), first t<0 with arms in different cycles')
for iss in ISS:
    S0, S1 = ISS[iss][:2]
    for t in range(-1, -50, -1):
        if classify(iss, t)[0] == 'D':
            S = S0 + S1 * t; print(' issuer %d t=%d: S=%d -> cycle of %d ; 9S-1=%d -> cycle of %d' % (iss, t, S, min(cyc(S, 1)[0], key=abs), 9 * S - 1, min(cyc(9 * S - 1, 1)[0], key=abs))); break
print('== 3. Green function of the embedded excursion (SSRW from -1, killed on return to -1): expected visits to level e, exact on [-1-L, -1+L] truncation L=400 via gambler ruin')
# visits to e>=0: P(first step up)=1/2 * P_0(hit e before -1)=1/(e+1) * mean visits 2(e+1)  = 1
for e in (0, 1, 5, -2, -3, -7):
    k = abs(e + 1); print('  e=%d: 1/2 * 1/%d * %d = %s' % (e, k, 2 * k, F(1, 2) * F(1, k) * 2 * k))
import random
rnd = random.Random(3); N = 200000; vis = {}
for _ in range(N):
    e = -1 + rnd.choice((1, -1)); n = 0
    while e != -1 and n < 2000:
        if -6 <= e <= 6: vis[e] = vis.get(e, 0) + 1
        e += rnd.choice((1, -1)); n += 1
print('  Monte Carlo (2e5 excursions, truncated at 2000 steps, evidence only):', {e: round(v / N, 3) for e, v in sorted(vis.items())})
m = (sqrt(.5) + sqrt(1.5)) / 2
def v2(n):
    k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
pos = sum((4 + v2(e)) * m**(e + 1) for e in range(1, 4000)); neg = sum((4 + v2(e)) * m**(e - 1) for e in range(2, 4000))
for g, lab in ((1, 'Green 1 on both sides (classical value)'), (2, 'Green 2 on e>=0 (n-bb44e9aa83)')):
    S = 1 + 4 + g * m / (1 - m) + g * pos + neg
    print('== 4. m=%.6f  S=%.2f  S/sqrt2=%.2f  [%s]' % (m, S, S / sqrt(2), lab))
print('== 5. steering: from every (-1,D), |D|<=20000, BFS/greedy descent reaches (0,0)')
from functools import lru_cache
import collections
def bfs(D0, maxlen=14, box=64):
    q = collections.deque([((-1, D0), 0)]); seen = {(-1, D0)}
    while q:
        (e, D), l = q.popleft()
        if (e, D) == (0, 0): return l
        if l == maxlen: continue
        for p in (0, 1):
            s = step(e, D, p)
            if s not in seen and abs(s[1]) <= box * 3**abs(s[0]) and abs(s[0]) <= 4: seen.add(s); q.append((s, l + 1))
    return None
base = {D: bfs(D) for D in range(-40, 41)}
assert all(v is not None for v in base.values()), [D for D, v in base.items() if v is None]
def descend(D):
    """one round of the repaired reduction of n-bb44e9aa83; returns new D at e=-1 (or 0-state absorbed -> None)"""
    while D % 2 == 0 and D != 0: D //= 2                       # p=0 at e=-1
    if abs(D) <= 40: return D
    e = -1
    if D > 0:
        for p in (0,): e, D = step(e, D, p)
        while D % 2 == 0: e, D = step(e, D, 0)
        e, D = step(e, D, 0)
        while D % 2 == 0: e, D = step(e, D, 0)
        e, D = step(e, D, 1)
        if (e, D) == (0, 0): return 0
        while D % 2 == 0: e, D = step(e, D, 0)
        e, D = step(e, D, 1)
    else:
        e, D = step(e, D, 1)
        while D % 2 == 0: e, D = step(e, D, 0)
        e, D = step(e, D, 0)
    assert e == -1; return D
worst = 0
for D0 in range(-20000, 20001):
    D = D0; r = 0
    while abs(D) > 40:
        D2 = descend(D); assert abs(D2) < abs(D) or abs(D2) <= 40, (D0, D, D2); D = D2; r += 1
    worst = max(worst, r)
print('   ok; base |D|<=40 by BFS (max word %d), reduction strictly decreases |D| above 40, at most %d rounds' % (max(base.values()), worst))
print('== 6. SRW floor: merged measure by depth n <= P(SSRW from e0 reaches -1 within n steps) (unique entrance (-1,-1) while e>=0, D<0)')
def hit(e0, n):  # P(max_{k<=n} of SSRW >= e0+1)
    a = e0 + 1; tot = 0
    for h in range(n + 1):
        s = 2 * h - n
        if s >= a: tot += 2 * comb(n, h) if s > a else comb(n, h)
    return F(tot, 2**n)
depth = int(sys.argv[1]) if len(sys.argv) > 1 else 26
for iss in ISS:
    e0 = ISS[iss][3]; out, cur = dp(iss, depth)
    d, a, ns = out[-1]
    print(' issuer %d: exact absorbed by depth %d = %d/2^%d = %.4f%% (distinct states %d); SRW ceiling at that depth %.2f%%; ceiling 1-(e0+1)sqrt(2/(pi n)): n=1e4 %.3f, n=1e6 %.4f' % (
        iss, d, a // 2**(depth - d), d, 100 * a / 2**depth, ns, 100 * float(hit(e0, d)), 1 - (e0 + 1) * sqrt(2 / (3.14159265 * 1e4)), 1 - (e0 + 1) * sqrt(2 / (3.14159265 * 1e6))))
