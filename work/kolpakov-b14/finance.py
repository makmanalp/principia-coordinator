#!/usr/bin/env python3
"""Step 5: the financed trit classes, with first cofactor, gate witness, price inequality and integer replay.  Dingus79, stdlib.
Usage: python3 -I finance.py FLOOR_DIR
Floor witness used (sound disjuncts of Row314StratifiedPrice.Floor only):
  127 ray:  D = parent(127+288u) = 36658 + 82944u  and  Foot(parent(226+512u)) = Foot(65170 + 147456u), Foot gate c + s w, w >= 0;
  Interior: D = c + s w, w >= 0, a receipt of Row314InteriorBooks (LowDonors via JointInterior.Donors).
Then stock(D) = D (companion five, not Raised, Floor) and the purchase needs D < 2^65 S."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from b14lib import *
CAT = catalogue(sys.argv[1])
G = {(kd, k, i): (a, s) for kd in CAT for k, i, a, s in CAT[kd]}
x0, x1 = fwd(S0, S1)[:2]; y0, y1 = fwd(9 * S0 - 1, 9 * S1)[:2]
DON = [('straight', 61, 14732725529436770098, 2**61 * 9), ('crossed', 67, 942894433882340020018, 2**67 * 9), ('crossed', 53, 6394412122112818, 2**53),
       ('straight', 48, 5395285228017970, 2**48 * 27)]
RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))
allc = []
for o, k, D0, D1 in DON:
    mult = 1 if D1 % 9 == 0 else 9          # slope not divisible by 9: D = 1 mod 9 only on t = 0 mod 9
    assert D0 % 2304 == 2098 and (D1 * mult) % 2304 == 0 and not any(meet(D0, D1 * mult, r, m) for r, m in RAISED)
    assert D0 < 2**65 * S0 and D1 <= 2**65 * S1
    lo, up = fwd(D0, D1), fwd(9 * D0 - 1, 9 * D1)
    assert lo[2] == up[2] == k and ((lo[:2], up[:2]) == ((x0, x1), (y0, y1)) if o == 'straight' else (lo[:2], up[:2]) == ((y0, y1), (x0, x1)))
    print('%s donor, clocks %d/29: D(t) = %d + %d t%s; contacts hold as affine forms; D < 2^65 S coefficientwise; never Raised' % (o, k, D0, D1, '' if mult == 1 else ' (a caller only on t = 0 mod 9)'))
    for h in keep_hits(CAT, D0, D1 * mult):
        kind, book, idx, t0, tm = h; t0 *= mult; tm *= mult
        if kind.startswith('127ray') or kind == 'direct:Interior':
            d = D0 + D1 * t0
            if kind.startswith('127ray'):
                u = (d - 36658) // 82944; assert 36658 + 82944 * u == d
                c, s = G[('Foot', book, idx)]; w, r = divmod(65170 + 147456 * u - c, s)
            else:
                c, s = G[('Interior', book, idx)]; w, r = divmod(d - c, s)
            assert r == 0 and w >= 0 and d % 9 == 1 and (D1 * tm) % 9 == 0
            for t in (t0, t0 + tm, t0 + 2 * tm):
                d = D0 + D1 * t; sv = S0 + S1 * t; a, b = Tk(d, k), Tk(9 * d - 1, k); p, q = Tk(sv, 29), Tk(9 * sv - 1, 29)
                assert ((a, b) == (p, q) if o == 'straight' else (a, b) == (q, p)) and d < 2**65 * sv
            print('   FLOOR  %-22s t = %d mod 3^%d ; first cofactor t = %d: D = %d, gate index w = %d >= 0, D/S = 2^%.2f < 2^65' %
                  ('%s %s[%d]' % (kind, book, idx), t0, v3(tm), t0, D0 + D1 * t0, w, __import__('math').log2((D0 + D1 * t0) / (S0 + S1 * t0))))
            assert tm == 3**v3(tm); allc.append((t0, tm, k))
        else:
            print('   (%s %s[%d] on t = %d mod 3^%d: not a Floor witness%s)' % (kind, book, idx, t0, v3(tm), '; Foot for every t: Middle, stock 2^65 D > 2^65 S' if tm == 1 else ''))
# disjointness of the financed classes
from fractions import Fraction
cl = 0
for i in range(len(allc)):
    for j in range(i):
        (a, m, _), (b, n, _) = allc[i], allc[j]
        if (a - b) % min(m, n) == 0: cl += 1; print('   overlap:', allc[i], allc[j])
print('financed trit classes: %d, pairwise overlaps: %d, total density %.3e' % (len(allc), cl, float(sum(Fraction(1, m) for _, m, _ in allc))))
