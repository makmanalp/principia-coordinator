#!/usr/bin/env python3
"""Helpers adjacent to an arm at some class of depth <= H (first generation), written as global forms in t.
Usage: pypy3 -I shallow.py H PART NPARTS OUT   (nodes (h,t0) with t0 % NPARTS == PART; the root goes to part 0)
A helper found on the class t = t0 + 2^h s as f + d s is rewritten phi(t) = (f - (d/2^h) t0) + (d/2^h) t and kept only if
it passes every premise as a form valid for ALL t >= 0 (check_helper at the root budget); the others are counted."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import *
H, part, nparts, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
F = Finder(); t00 = time.time(); kept = {}; local_only = 0; nn = 0
fh = open(out, 'w')
fh.write('# h\tt0\tarm\tconstant\tslope\tkind\tticket   (helper constant + slope*t for all t >= 0; adjacent to the arm on t = t0 mod 2^h)\n')
for h in range(H + 1):
    for t0 in range(2**h):
        if t0 % nparts != part: continue
        nn += 1
        for nm, V in zip('XY', arms(t0, h)):
            for f, d, side, idx in F.search(V[0], V[1], t0, h):
                F.check_helper(f, d, idx, t0, h)
                ok = d % 2**h == 0
                if ok:
                    dl = d >> h; p0 = f - dl * t0
                    try: F.check_helper(p0, dl, idx, 0, 0)
                    except AssertionError: ok = False
                if not ok: local_only += 1; continue
                if (p0, dl) not in kept:
                    kept[(p0, dl)] = 1
                    fh.write('%d\t%d\t%s\t%d\t%d\t%s\t%s\n' % (h, t0, nm, p0, dl, F.cat[idx][0], F.cat[idx][1]))
        if nn % 8 == 0: fh.flush(); sys.stderr.write('h %d t0 %d nodes %d kept %d local-only %d %.0fs\n' % (h, t0, nn, len(kept), local_only, time.time() - t00)); sys.stderr.flush()
fh.close()
sys.stderr.write('DONE nodes %d kept %d local-only %d %.0fs\n' % (nn, len(kept), local_only, time.time() - t00))
