#!/usr/bin/env python3
"""Re-centre our transported helpers on the line-nine buyer's arms.
For each transported helper (Y, catalogue class a_c mod M_c, tag) and each template (h, d), h in {0,1}, d in {0,1,-1,-5,-17}:
the centre is X*(h,d) = Y (a_h - d) / 3^k_h (arms T_h = a_h + 3^k_h m of T(B), T(9B-1)); DoC's centring is |X - X*| < Y/3^k_h.
We enumerate EVERY X = a_c mod M_c in that open window (cap CAP per template, truncations counted), then keep those passing
our exact first-level premises on line nine (checker order of work/shield-rays/replay.py) and the P/F footmatch.
Each kept helper carries its rank in the window: 'near' = the class element nearest X*, 'adj' = the other neighbour of X*
(floor/ceil snap), 'far' = any other window element.  Stdlib, exact.
Usage: python3 -I recentre.py LEAN_DIR POOL.b64 transported_l9.tsv > recentred_l9.tsv"""
import sys, os, json
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
D, POOL, TSV = sys.argv[1:4]
sys.argv = [sys.argv[0], D, POOL]
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()): import pool as pl      # our footmatch (second) and catalogue parsers
from common9 import *
from math import gcd, floor
from collections import Counter
CAP = 64
def premises(X, Y, tagc, ac, Mc):
    if not (X > 0 and X % 9 == 1 and Y % 9 == 0): return '1 positive, 1 mod 9'
    if not (X < 2**30 * A9 and Y <= 2**30 * S9): return '2 budget f < 2^30 B'
    if (X - 2098) % 2304 or Y % 2304: return '3 f = 2098 mod 2304'
    for h, p in [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]:
        if (X - h) % gcd(Y, p) == 0: return '4 avoids Raised'
    if (X - ac) % Mc or Y % Mc or (tagc in 'RPF' and X < ac): return '5 catalogue ray'
    if Y % 9437184: return '6 slope = 0 mod 2^20*9'
    return 'ok'
stat = Counter(); trunc = 0; out = {}
rows = [l.rstrip('\n').split('\t') for l in open(TSV)]
for src, r in enumerate(rows):
    X0, Y, tagc, tag, ac, Mc = int(r[0]), int(r[1]), r[2], json.loads(r[3]), int(r[4]), int(r[5])
    for h in (0, 1):
        ah, k = ARMS[h]
        for d in DS:
            xs = Fr(Y * (ah - d), 3**k); w = Fr(Y, 3**k)
            lo = ac + (floor((xs - w - ac) / Mc) + 1) * Mc      # first class element > xs - w
            hi = ac + (-floor(-(xs + w - ac) / Mc) - 1) * Mc     # last class element < xs + w
            fl = ac + floor((xs - ac) / Mc) * Mc; ce = fl + Mc
            if hi < lo: cands = []
            elif (hi - lo) // Mc + 1 <= CAP: cands = list(range(lo, hi + 1, Mc))
            else:                                              # keep the CAP class elements nearest X*
                trunc += 1; j = CAP // 2
                cands = [x for x in range(fl - (j - 1) * Mc, ce + j * Mc, Mc) if lo <= x <= hi]
            near = fl if xs - fl <= ce - xs else ce
            for x in cands:
                rank = 'near' if x == near else ('adj' if x in (fl, ce) else 'far')
                p = premises(x, Y, tagc, ac, Mc)
                if p == 'ok' and not pl.second((x, Y), tag): p = '7 footmatch'
                stat[(rank, p)] += 1
                if p != 'ok': continue
                assert (h, d) in centred(x, Y)
                key = (x, Y)
                o = out.get(key)
                rk = {'near': 0, 'adj': 1, 'far': 2}[rank]
                if o is None or rk < o[0]: out[key] = (rk, h, d, src, tagc, json.dumps(tag, separators=(',', ':')))
for (rank, p), n in sorted(stat.items()): sys.stderr.write('%6d %s %s\n' % (n, rank, p))
sys.stderr.write('windows truncated at CAP=%d: %d; distinct kept helpers %d (near %d, adj %d, far %d)\n' % (
    CAP, trunc, len(out), *[sum(1 for v in out.values() if v[0] == i) for i in range(3)]))
print('#X\tY\trank\th\td\tsrc_row\ttagc\ttag')
for (x, Y), (rk, h, d, src, tagc, tag) in sorted(out.items()):
    print(x, Y, ('near', 'adj', 'far')[rk], h, d, src, tagc, tag, sep='\t')
