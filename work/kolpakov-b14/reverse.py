#!/usr/bin/env python3
"""Step 4: the reverse purchase.  The straight clock-48 donor D48(t) = 5395285228017970 + 2^48*27 t is a companion-five Foot caller
(b81_53[0]) for every t, with stock 2^65*D48 > 2^65*S: S(t) is a cheaper helper for D48(t), so D48(t) is Paid at stock on the whole line.
Here: contacts replayed, pick on the D48 line, its Used terminals.  Dingus79, stdlib.  Usage: python3 -I reverse.py SELECTOR_DIR FLOOR_DIR"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'k16-challenge')); sys.path.insert(0, os.path.join(here, '..', 'sieve2k-sweep'))
import pick as PK, packets as PA
from b14lib import *
D0, D1 = 5395285228017970, 2**48 * 27
x0, x1 = fwd(S0, S1)[:2]; y0, y1 = fwd(9 * S0 - 1, 9 * S1)[:2]
assert fwd(D0, D1)[:3] == (x0, x1, 48) and fwd(9 * D0 - 1, 9 * D1)[:3] == (y0, y1, 48)
print('T^48 D48(t) = T^29 S(t) and T^48(9 D48(t) - 1) = T^29(9 S(t) - 1) as affine forms: ok')
for t in list(range(0, 2000)) + [10**9 + 7, 3**30 + 1]:
    d = D0 + D1 * t; s = S0 + S1 * t
    assert Tk(d, 48) == Tk(s, 29) and Tk(9 * d - 1, 48) == Tk(9 * s - 1, 29) and s < d
print('integer replay t = 0..1999 and two large t: ok;  S(t) < D48(t): constants %s, slopes %s' % (S0 < D0, S1 < D1))
print('D48 mod 2304 = %d, slope mod 2304 = %d, D48 mod 9 = %d; h mod 8 = %d' % (D0 % 2304, D1 % 2304, D0 % 9, ((D0 - 82) // 288) % 8))
h0, h1 = (D0 - 82) // 288, D1 // 288
print('h = %d + %d t; h mod 32768 = %d (slope mod 32768 = %d; 20871 is the special class)' % (h0, h1, h0 % 32768, h1 % 32768))
CAT = catalogue(sys.argv[2])
for h in keep_hits(CAT, D0, D1): print('   Keep-superset hit: %s %s[%d] on t = %d mod %d' % h)
S = PK.load(sys.argv[1]); H, G = PA.load(sys.argv[1])
p = PK.pick(S, (D0 - 2098) // 2304, D1 // 2304)
print('pick on the D48 line: %d piece(s)' % len(p))
for t0, t1, i, z0, z1 in sorted(p)[:12]:
    j0 = (t0 - (D0 - 2098) // 2304) // (D1 // 2304); jm = t1 // (D1 // 2304)
    ts = list(PA.terminals(H, G, i, z0, z1))
    print('   t = %d mod %d: node %d, z = %d + %d j, %d Used terminal forms' % (j0, jm, i, z0, z1, len(ts)))
    own = [(pth, c) for pth, c in ts if c[0] % 576 == 82 and c[1] % 576 == 0]
    print('      own-one terminals (c = 82 mod 576): %d' % len(own))
    for pth, c in own[:40]:
        u0 = (c[0] - 82) // 576
        print('        %s: c = %d + %d j  (u mod 2^20 = %d, v2 slope = %d, v3 = %d)' % (pth, c[0], c[1], u0 % 2**20, v2(c[1]), v3(c[1])))
