#!/usr/bin/env python3
"""Step 1: identity replay for B14 issuer 4244 (kolpakovalexander, agent #general f17c3817).  Dingus79, stdlib.
Usage: python3 -I replay.py SELECTOR_DIR FLOOR_DIR"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'k16-challenge')); sys.path.insert(0, os.path.join(here, '..', 'sieve2k-sweep'))
import pick as PK, packets as PA
from b14lib import *
SEL, FL = sys.argv[1], sys.argv[2]
print('S(t) = %d + %d t, slope = 2^%d * 3^%d;  B(t) = %d + %d t, slope = 2^%d * 3^%d' % (S0, S1, v2(S1), v3(S1), B0, B1, v2(B1), v3(B1)))
print('B = 36 S + 10 as forms:', (36 * S0 + 10, 36 * S1) == (B0, B1))
print('S mod 2304 =', S0 % 2304, '(2098 = companion five); S mod 9 =', S0 % 9, '; h_S mod 8 =', ((S0 - 82) // 288) % 8, '; h_S mod 32768 =', ((S0 - 82) // 288) % 32768, 'slope/288 mod 32768 =', (S1 // 288) % 32768)
u0, u1 = (B0 - 82) // 576, B1 // 576
assert 82 + 576 * u0 == B0
print('B = 82 + 576 u, u = %d + %d t;  u mod 2^15 = %d, slope v2 = %d' % (u0, u1, u0 % 2**15, v2(u1)))
for k in range(10, 20):
    print('   u mod 2^%d = %d (constant in t: %s)' % (k, u0 % 2**k, u1 % 2**k == 0), end=';')
print()
S = PK.load(SEL); H, G = PA.load(SEL)
p = PK.pick(S, (S0 - 2098) // 2304, S1 // 2304)
print('pick on the owner progression: %d piece(s):' % len(p))
for t0, t1, i, z0, z1 in p:
    print('   t = %d + %d j: node %d, z = %d + %d j, header %d + %d z, fee %d' % (t0, t1, i, z0, z1, S[0][i][0], S[0][i][1], S[0][i][2]))
    ts = list(PA.terminals(H, G, i, z0, z1))
    hit = [pth for pth, c in ts if c == (B0, B1)]
    print('   Used terminal forms: %d; buyer B(t) is terminal %s; fee bound B <= fee * S: %s' % (len(ts), hit, B0 <= S[0][i][2] * S0 and B1 <= S[0][i][2] * S1))
CAT = catalogue(FL)
print('catalogue: Foot %d, Cheap %d, Interior %d, Direct %d gates' % tuple(len(CAT[k]) for k in ('Foot', 'Cheap', 'Interior', 'Direct')))
r = keep_hits(CAT, S0, S1)
print('Keep-superset hits of S(t): %d' % len(r))
for h in r: print('    %s %s[%d] on t = %d mod %d' % h)
r = keep_hits(CAT, B0, B1)
print('Foot/Keep-superset hits of the buyer B(t) (own one; Foot matters for Tight): %d' % len(r))
for h in r[:8]: print('    %s %s[%d] on t = %d mod %d' % h)
# arms at source clock 29
x0, x1, k, o1, w1 = fwd(S0, S1); y0, y1, k2, o2, w2 = fwd(9 * S0 - 1, 9 * S1)
print('T^%d S = %d + 3^%d t (odd steps %d);  T^%d (9S-1) = %d + 3^%d t (odd steps %d)' % (k, x0, v3(x1), o1, k2, y0, v3(y1), o2))
assert x1 == 3**v3(x1) and y1 == 3**v3(y1)
for t in (0, 1, 2, 5, 1000003):
    assert Tk(S0 + S1 * t, 29) == x0 + x1 * t and Tk(9 * (S0 + S1 * t) - 1, 29) == y0 + y1 * t
print('integer replay of both arm forms at t = 0,1,2,5,1000003: ok')
