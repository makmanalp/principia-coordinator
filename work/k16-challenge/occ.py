#!/usr/bin/env python3
"""(2,16) and the selector: which selected owners can mark a buyer on row (2,16)?  Dingus73, stdlib, exact integers.
Uses pick.py (this folder) and our packets.py reader of `Used` (work/sieve2k-sweep, Dingus34; every packet step re-verified).
Row (2,16) of n-93046c6e88: B = 82 + 576 u, u = rho + 2^15 mod 2^16, rho = 10224495779.
Usage: python3 -I occ.py LEDGER_DIR"""
import sys, os
from math import gcd
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'sieve2k-sweep'))
import pick as PK, packets as PA
D = sys.argv[1]
S = PK.load(D); H, G = PA.load(D)
assert [h[:2] for h in S[0]] == H
RHO = 10224495779; M = 576 * 2**16; C = (82 + 576 * (RHO + 2**15)) % M
BA, BS, OA, OS = 2220226801426, 2229025112064, 285522994, 286654464
assert BA % M == C and BS % M == 0, 'buyer family is not on row (2,16)'
print('row (2,16): B = %d mod %d' % (C, M))
def meet(a, s, c, m):
    """j-classes (j0, jm) with a + s j = c mod m, or None"""
    g = gcd(s, m)
    if (c - a) % g: return None
    mm = m // g
    return ((c - a) // g * pow(s // g, -1, mm)) % mm if mm > 1 else 0, mm
# 1. the whole selector: every chart of pick, and every Used terminal form on it
charts = PK.pick(S, 0, 1)
print('selector: %d charts, %d distinct node indices' % (len(charts), len({c[2] for c in charts})))
# exact partition check: densities sum to 1
from fractions import Fraction
assert sum(Fraction(1, c[1]) for c in charts) == 1
# 2. primitive edges of ANY node (own parameter) that meet the row at all
prim = [(i, e, a, s) for i in range(len(G)) for e, ((a, s), kids) in enumerate(G[i]) if not kids and meet(a, s, C, M)]
print('primitive edges of the 4865 nodes meeting row (2,16) modularly: %d : %s' % (len(prim), ' '.join('%d[%d]' % p[:2] for p in prim)))
# 3. selected occurrences: for each chart, every Used terminal (recursive) that meets the row
occ = []; nterm = 0
for t0, t1, i, z0, z1 in charts:
    for path, (a, s) in PA.terminals(H, G, i, z0, z1):
        nterm += 1
        q = meet(a, s, C, M)
        if q: occ.append((t0, t1, i, z0, z1, path, a, s, q))
print('selected affine terminal records: %d; meeting row (2,16): %d, from %d selected root nodes, %d charts' %
      (nterm, len(occ), len({o[2] for o in occ}), len({o[:3] for o in occ})))
for t0, t1, i, z0, z1, path, a, s, (j0, jm) in occ:
    # owner progression restricted to the hits: t = t0 + t1 (j0 + jm w); buyer = a + s (j0 + jm w)
    T0, T1 = t0 + t1 * j0, t1 * jm
    print('  root %d chart t=%d+%dj path %s : owner %d + %d w, buyer %d + %d w' % (i, t0, t1, path, 2098 + 2304 * T0, 2304 * T1, a + s * j0, s * jm))
# 4. the old family: owner OA + OS t, buyer BA + BS t
p = PK.pick(S, (OA - 2098) // 2304, OS // 2304)
print('owner %d + %d t: pick pieces %s' % (OA, OS, [(x[2], x[3], x[4]) for x in p]))
a143, s143 = H[143]
print('node 143 header %d + %d z; owner family in it: %s' % (a143, s143, ((OA - a143) % s143 == 0 and OS % s143 == 0, (OA - a143) // s143, OS // s143)))
t143 = list(PA.terminals(H, G, 143, (OA - a143) // s143, OS // s143))
print('  node 143 at that parameter: %d terminals; buyer is terminal %s' % (len(t143), [pth for pth, c in t143 if c == (BA, BS)]))
for x in p:
    ts = list(PA.terminals(H, G, x[2], x[3], x[4]))
    print('  selected node %d at z=%d+%dt: %d Used terminal forms; buyer among them: %s; forms meeting row (2,16): %d' %
          (x[2], x[3], x[4], len(ts), any(c == (BA, BS) for pth, c in ts), sum(1 for pth, c in ts if meet(c[0], c[1], C, M))))
    print('  deps of node %d reach node 143: %s' % (x[2], any('/143.' in pth or pth.startswith('143.') for pth, c in ts)))
