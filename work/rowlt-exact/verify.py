#!/usr/bin/env python3
"""Exact integer replay of single-helper leaves from single.c, on the neighbour ray B'(n) = B0 + 2^30 3^8 e + 2^30 3^9 n.
Cannoli3 (Opus 5.5), 12 Dec 2026.  Stdlib only.
Usage: python3 -I verify.py PURE_LABELS_FILE(labels_hc_e1.txt with HELPER lines) LEAVES CLASSES e [samples]
For every S/X leaf (residue r, depth d, helper i):
  * the class n = r mod 2^d is intersected with each Shield class (c mod 2^b) of CLASSES that it meets;
  * for `samples` values of n in the intersection (first ones and random large ones) it checks, with plain integers,
      Meets(B', f) and Meets(9B'-1, 9f-1)            (S, straight: Row314CommonRank.Paid third disjunct), or
      Meets(B', 9f-1) and Meets(9B'-1, f)            (X, crossed: Row314PaidCrossed.Crossed),
    where Meets x y := exists i j, T^i x = T^j y (shortcut map), found by walking both orbits to 1;
  * and the price premises of the helper form f(n) = a + s n (budget, residues) that Ray40HelperPrice.Fit uses:
      0 < f, f % 9 = 1, f % 2304 = 2098, f not Raised (Row314OwnThreeFourFive.Raised), f < 2^30 B'.
Prints a summary and the ratio f/B' range per leaf type."""
import sys, random
from math import gcd
LAB, LEAVES, CLASSES, e = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
NS = int(sys.argv[5]) if len(sys.argv) > 5 else 4
B0 = 27023769890578
def Bp(n): return B0 + 2**30 * 3**8 * e + 2**30 * 3**9 * n
helpers = {}
for line in open(LAB):
    if line.startswith('HELPER'):
        _, i, a, s = line.split()[:4]; helpers[int(i)] = (int(a), int(s))
classes = [tuple(map(int, l.split()[:2])) for l in open(CLASSES) if l.strip() and not l.startswith('#')]
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def orbit(x):
    seen = {}
    i = 0
    while x not in seen:
        seen[x] = i
        if x == 1: break
        x = T(x); i += 1
        assert i < 10**6
    return seen
def meets(x, y):
    ox = orbit(x)
    j = 0
    while y not in ox:
        y = T(y); j += 1
        assert j < 10**6
    return True
def raised(b): return b % 2304 == 1522 or b % 4608 == 370 or b % 9216 == 2674 or b % 9437184 == 6010930
rng = random.Random(12)
stat = {}; ratio = {}
bad = []
for line in open(LEAVES):
    r, d, t, i = line.split(); r, d, i = int(r), int(d), int(i)
    if t == 'M': continue
    a, s = helpers[i]
    for c, b in classes:
        m = max(d, b)
        if (r - c) % (2 ** min(d, b)): continue
        # n = n0 mod 2^m with n0 = r mod 2^d and c mod 2^b
        n0 = r if d >= b else c
        ns = [n0 + 2**m * k for k in range(NS // 2)] + [n0 + 2**m * rng.randrange(1, 2**40) for _ in range(NS - NS // 2)]
        for n in ns:
            B = Bp(n); f = a + s * n
            ok_price = f > 0 and f % 9 == 1 and f % 2304 == 2098 and not raised(f) and f < 2**30 * B
            if t == 'S': ok = meets(B, f) and meets(9 * B - 1, 9 * f - 1)
            else: ok = meets(B, 9 * f - 1) and meets(9 * B - 1, f)
            stat[(t, ok, ok_price)] = stat.get((t, ok, ok_price), 0) + 1
            q = f / B; lo, hi = ratio.get(t, (q, q)); ratio[t] = (min(lo, q), max(hi, q))
            if not (ok and ok_price): bad.append((r, d, t, i, n))
print('checks (type, meets, price premises): count', sorted(stat.items()))
print('f/B\' range per type', ratio)
print('failures', bad[:10])
