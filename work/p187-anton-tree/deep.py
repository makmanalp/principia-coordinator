"""Deeper probes: item 2 safe classes for lam = 3,5,7,1 mod 8 up to r, and near-exceptional states."""
from __future__ import annotations
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from tree import item2_deeper, restart_chain

for a in range(5, 16):
    out = []
    for base in ((Fr(3), Fr(7)), (Fr(5), Fr(5))):
        for u in (1, 3, -1):
            for dE in (0, 8**a, 5 * 8**a):
                lam = base[0] + 8**a * u
                rows = restart_chain(lam, base[1] + dE, 3 * a + 10, dmax=3 * a + 10)
                out.append(rows[0][4])
    print(f"near-exceptional, lam dev 8^{a}: first-loss lengths {sorted(set(out))} (a+2={a+2})", flush=True)
item2_deeper(int(sys.argv[1]))
