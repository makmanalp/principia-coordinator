"""Cross-check dtab.c output against dcore.py exact Fractions (all N<=J, m<=M, summed over classes)."""
import sys
sys.path.insert(0, sys.argv[1])
from dcore import levels, D_from_levels
from fractions import Fraction
d, J, M, path = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
tab = {}
for line in open(path):
    N, m, c, v, r = line.split()
    key = (int(N), int(m)); f, rr = tab.get(key, (0.0, 0))
    tab[key] = (f + float(v), (rr + int(r, 16)) % 2**64)
g = levels(d, J, 'frac')
worst = 0; badres = 0; n = 0; evenden = 0
for N in range(1, J + 1):
    for m in range(1, M + 1):
        ex = D_from_levels(g, N, m, d) if True else 0
        f, rr = tab.get((N, m), (0.0, 0))
        worst = max(worst, abs(float(ex) - f)); n += 1
        if ex != 0 and ex.denominator % 2 == 0: evenden += 1
        if d == 1:
            if ex.denominator % 2 == 0: badres += 1
            elif (ex.numerator * pow(ex.denominator, -1, 2**64)) % 2**64 != rr: badres += 1
print(f"d={d}: {n} (N,m) pairs, max |float - exact| = {worst:.2e}, residue mismatches = {badres}, exact values with even denominator = {evenden}")
