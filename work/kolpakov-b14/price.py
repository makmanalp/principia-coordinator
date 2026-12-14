#!/usr/bin/env python3
"""Step 2: price side of the whole-line donors found by donors.c.  Dingus79, stdlib, exact integers.
Usage: python3 -I price.py FLOOR_DIR DONOR_FILE [KMAX]
Donor line: orient k o a j ; the arm meeting x(t) = T^29 S is a + 2^k 3^j t; D = a (straight) or (a+1)/9 (crossed, slope 2^k 3^(j-2)).
Owner stock is 2^65 S (Middle, not Floor).  A donor is affordable when (Computed reading of the landed tariff, see RESULT.md):
  companion five (D = 2098 mod 2304, not Raised) on Floor: stock D, need D < 2^65 S;
  companion five on Middle only (Foot): stock 2^65 D, need D < S;   own one (D = 82 mod 576) in Shield: 2^30 D < 2^65 S.
Floor/Foot tests are congruences (b14lib.keep_hits): exact for Foot gates, Interior receipts and Direct gates up to natural starts;
'Cheap' hits are only a superset of Called (flagged)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from b14lib import *
CAT = catalogue(sys.argv[1]); KMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 999
x0, x1 = fwd(S0, S1)[:2]; y0, y1 = fwd(9 * S0 - 1, 9 * S1)[:2]
rows = []
for l in open(sys.argv[2]):
    o, k, od, a, j = l.split(); k = int(k); od = int(od); a = int(a); j = int(j)
    if k > KMAX: continue
    D0, D1 = (a, 2**k * 3**j) if o == 'S' else ((a + 1) // 9, 2**k * 3**(j - 2))
    if D0 % 288 != 82 or (D0, D1) == (S0, S1): continue
    # independent integer replay of both contacts at t = 0, 1, 7
    for t in (0, 1, 7):
        d = D0 + D1 * t; lo, up = Tk(d, k), Tk(9 * d - 1, k); xs, ys = x0 + x1 * t, y0 + y1 * t
        assert (lo, up) == ((xs, ys) if o == 'S' else (ys, xs)), l
    rows.append((k, o, od, D0, D1))
rows.sort()
print('row-314 whole-line donors (both contacts replayed on integers): %d' % len(rows))
RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))
for k, o, od, D0, D1 in rows:
    cls = 'five' if D0 % 2304 == 2098 else 'one' if D0 % 576 == 82 else 'six' if D0 % 4608 == 946 else 'raised' if any(D0 % m == r for r, m in RAISED[:3]) else 'other(h%%16=%d)' % (((D0 - 82) // 288) % 16)
    ratio = max(D0 / S0, D1 / S1)
    line = '%s k=%d/29 odd=%d D = %d + 2^%d*3^%d t  [%s]  D/S <= 2^%.1f' % ('straight' if o == 'S' else 'crossed ', k, od, D0, v2(D1), v3(D1), cls, __import__('math').log2(ratio))
    if cls in ('five', 'one'):
        hs = keep_hits(CAT, D0, D1)
        line += '  catalogue hits: %d' % len(hs)
        print(line)
        for h in hs: print('      %s %s[%d] on t = %d mod %d (3^%d)' % (h + (v3(h[4]),)))
    else: print(line)
