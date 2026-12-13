#!/usr/bin/env python3
"""Pool B' generator for line nine (Pandoro48, follow-up of n-4ce0013262).  Stdlib, exact integers / Fractions.
For each slope Y in SLOPES, each catalogue gate g = (a_c, M_c) with M_c | Y (landed InteriorBooks receipts, tag I, and
DirectSupport gates, tag R; the same 589 gates recat.py reads), each template (h, d), h in {0,1}, d in {0,1,-1,-5,-17}:
X*(h,d) = Y (a_h - d) / 3^k_h; near = class element a_c mod M_c nearest X* (ties to the lower), adj = the other floor/ceil
neighbour.  NO centring-window filter (recat.py required |X - X*| < Y/3^k); column w_in says whether the window holds.
Each candidate must pass our exact first-level premises on line nine (same order as recentre.py / shield-rays/replay.py).
SLOPES:  low  = all Y = 2^a 3^b, b in {2,3,4}, a >= 20, Y <= 2^30 S9 (every slope the premises allow with v3(Y) <= 4)
         v4   = the b = 4 part of low only
         bsl  = the distinct slopes of recat_l9.tsv (B's slopes), to re-pick gates without the window
Usage: python3 -I gen.py LEAN_DIR {low|v4|bsl} [recat_l9.tsv.gz] > out.tsv"""
import sys, os, re, gzip
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'shield-rays'))
from common import interior_books, read
from common9 import *
from math import gcd, floor
from collections import Counter
D, which = sys.argv[1], sys.argv[2]
def premises(X, Y, tagc, ac, Mc):
    if not (X > 0 and X % 9 == 1 and Y % 9 == 0): return '1 positive, 1 mod 9'
    if not (X < 2**30 * A9 and Y <= 2**30 * S9): return '2 budget f < 2^30 B'
    if (X - 2098) % 2304 or Y % 2304: return '3 f = 2098 mod 2304'
    for hh, p in [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]:
        if (X - hh) % gcd(Y, p) == 0: return '4 avoids Raised'
    if (X - ac) % Mc or Y % Mc or (tagc in 'RPF' and X < ac): return '5 catalogue ray'
    if Y % 9437184: return '6 slope = 0 mod 2^20*9'
    return 'ok'
gates = [('I', '%s:%d' % (b, i), a, s) for b, v in interior_books(D).items() for i, (a, s, c, f) in enumerate(v)]
gates += [('R', 'gate%s' % i, int(a), int(s)) for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', read(D, 'DirectSupport'))]
if which in ('low', 'v4'):
    Ys = sorted(2**a * 3**b for b in ((2, 3, 4) if which == 'low' else (4,)) for a in range(20, 200) if 2**a * 3**b <= 2**30 * S9)
else:
    Ys = sorted({int(l.split('\t')[1]) for l in gzip.open(sys.argv[3], 'rt') if not l.startswith('#')})
stat = Counter(); out = {}
for Y in Ys:
    for tagc, gid, ac, Mc in gates:
        if Y % Mc: continue
        for h in (0, 1):
            ah, k = ARMS[h]
            for d in DS:
                xs = Fr(Y * (ah - d), 3**k); w = Fr(Y, 3**k)
                fl = ac + floor((xs - ac) / Mc) * Mc; ce = fl + Mc
                near = fl if xs - fl <= ce - xs else ce
                for x, rk in ((near, 0), (ce if near == fl else fl, 1)):
                    p = premises(x, Y, tagc, ac, Mc); stat[(rk, p)] += 1
                    if p != 'ok': continue
                    win = int(abs(x - xs) < w)
                    o = out.get((x, Y))
                    if o is None or rk < o[0]: out[(x, Y)] = (rk, h, d, tagc, gid, win, float(abs(x - xs) / Mc))
for (rk, p), n in sorted(stat.items()): sys.stderr.write('%8d rank%d %s\n' % (n, rk, p))
sys.stderr.write('slopes %d gates %d kept %d (near %d adj %d) window-centred %d\n' % (len(Ys), len(gates), len(out),
                 *[sum(1 for v in out.values() if v[0] == i) for i in range(2)], sum(v[5] for v in out.values())))
print('#X\tY\trank\th\td\ttagc\tgate\tw_in\tr_M')
for (x, Y), (rk, h, d, tagc, gid, win, rm) in sorted(out.items()):
    print(x, Y, ('near', 'adj')[rk], h, d, tagc, gid, win, '%.4f' % rm, sep='\t')
