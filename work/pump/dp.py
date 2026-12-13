#!/usr/bin/env python3
"""Exact first-merge and first-relay mass by clock on H1 (B = 18 mod 64), DP over pair states.  Stdlib, exact.
Usage: python3 -I dp.py DEPTH   -> dp_D<DEPTH>.tsv  (columns: free bits n, clock n+6, states, first-merge cells, cumulative merged
mass, unmerged mass, first-relay cells (unmerged paths, first caller return), cumulative relay mass)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from walk import step, run, H1_FORCED, H1_START
D = int(sys.argv[1]); INV2 = 41
cur = {(run(H1_START, H1_FORCED), 26, False): 1}      # (state, T^n B mod 81, relay already seen) -> number of paths
cm = Fraction(0); cr = Fraction(0)
with open('dp_D%d.tsv' % D, 'w') as fo:
    fo.write('# free_bits\tclock\tstates\tfirst_merge_cells\tcum_merged_mass\tunmerged_mass\tfirst_relay_cells\tcum_relay_mass\n')
    for n in range(1, D + 1):
        nxt = {}; fm = 0; fr = 0
        for (st, a, rs), c in cur.items():
            for b in (0, 1):
                s2 = step(st, b)
                if s2 == (0, 0): fm += c; continue
                a2 = (a * INV2) % 81 if b == 0 else ((3 * a + 1) * INV2) % 81
                r2 = rs
                if not rs and ((s2 == (2, -1) and a2 % 9 == 1) or (s2 == (-2, -1) and a2 == 8)): fr += c; r2 = True
                key = (s2, a2, r2); nxt[key] = nxt.get(key, 0) + c
        cur = nxt; cm += Fraction(fm, 1 << n); cr += Fraction(fr, 1 << n)
        line = '%d\t%d\t%d\t%d\t%.8f\t%.8f\t%d\t%.8f' % (n, n + 6, len(cur), fm, cm, 1 - cm, fr, cr)
        fo.write(line + '\n'); fo.flush(); print(line, flush=True)
