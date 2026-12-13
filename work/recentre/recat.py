#!/usr/bin/env python3
"""Variant B: keep (template, Y) of each transported helper, re-solve X so it is centred AND re-pick the catalogue gate.
For every distinct transported slope Y, every template (h, d) and every catalogue gate g = (a, s) of the landed
InteriorBooks receipts (tag I) and DirectSupport gates (tag R) with s | Y, take the class elements X = a mod s in DoC's
centring window |X - X*(h,d)| < Y/3^k_h (rank near / adj / far as in recentre.py; CAP per (template, gate)), and keep those
passing our exact first-level premises (recentre.premises; I and R carry no footmatch).  Stdlib, exact.
Usage: python3 -I recat.py LEAN_DIR POOL.b64 transported_l9.tsv > recat_l9.tsv"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here); sys.path.insert(0, os.path.join(here, '..', 'shield-rays'))
D, POOL, TSV = sys.argv[1:4]
from common import interior_books, read
import re
from common9 import *
from math import gcd, floor
from collections import Counter
CAP = 8
src = sys.argv[:]; sys.argv = [src[0], D, POOL, TSV]
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
    import recentre as rc                                   # premises() (runs its own pass silently; ~1 min)
gates = [('I', '%s:%d' % (b, i), a, s) for b, v in interior_books(D).items() for i, (a, s, c, f) in enumerate(v)]
gates += [('R', 'gate%s' % i, int(a), int(s)) for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', read(D, 'DirectSupport'))]
Ys = sorted({int(l.split('\t')[1]) for l in open(TSV)})
stat = Counter(); out = {}; trunc = 0
for Y in Ys:
    for tagc, gid, ac, Mc in gates:
        if Y % Mc: continue
        for h in (0, 1):
            ah, k = ARMS[h]
            for d in DS:
                xs = Fr(Y * (ah - d), 3**k); w = Fr(Y, 3**k)
                lo = ac + (floor((xs - w - ac) / Mc) + 1) * Mc
                hi = ac + (-floor(-(xs + w - ac) / Mc) - 1) * Mc
                fl = ac + floor((xs - ac) / Mc) * Mc; ce = fl + Mc
                near = fl if xs - fl <= ce - xs else ce
                if hi < lo: continue
                if (hi - lo) // Mc + 1 <= CAP: cands = range(lo, hi + 1, Mc)
                else:
                    trunc += 1; j = CAP // 2
                    cands = [x for x in range(fl - (j - 1) * Mc, ce + j * Mc, Mc) if lo <= x <= hi]
                for x in cands:
                    rank = 0 if x == near else (1 if x in (fl, ce) else 2)
                    p = rc.premises(x, Y, tagc, ac, Mc); stat[(rank, p)] += 1
                    if p != 'ok': continue
                    o = out.get((x, Y))
                    if o is None or rank < o[0]: out[(x, Y)] = (rank, h, d, tagc, gid)
for (rank, p), n in sorted(stat.items()): sys.stderr.write('%8d rank%d %s\n' % (n, rank, p))
sys.stderr.write('slopes %d gates %d truncated %d kept %d (near %d adj %d far %d)\n' % (len(Ys), len(gates), trunc, len(out),
                 *[sum(1 for v in out.values() if v[0] == i) for i in range(3)]))
print('#X\tY\trank\th\td\ttagc\tgate')
for (x, Y), (rk, h, d, tagc, gid) in sorted(out.items()):
    print(x, Y, ('near', 'adj', 'far')[rk], h, d, tagc, gid, sep='\t')
