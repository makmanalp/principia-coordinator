import sys
sys.path.insert(0, sys.argv[1])
from dcore import *
from fractions import Fraction
for d in (1, 5):
    g = levels(d, 5, 'frac')
    for (N, m) in [(1, 2), (2, 4), (3, 5), (3, 6), (4, 7), (2, 3), (3, 4), (4, 6), (5, 9)]:
        if N > 5: continue
        Dl = D_from_levels(g, N, m, d)
        b, tail = brute(N, m, d, 17)
        ok = b <= Dl <= b + tail
        print(f"d={d} N={N} m={m} D={Dl} ~{float(Dl):.12f} brute_k<=17={b} ({float(b):.12f}) tail<={float(tail):.2e} consistent={ok}")
