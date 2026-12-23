import sys
sys.path.insert(0, '.')
from josh_budget import exact_check, budget_bits
from math import log2
for lgn in (16, 18, 20, 24):
    n = 2 ** lgn
    d, k, w = 255, 242, 14
    L = (n - 1) // d
    for s, frac in ((1, 0.86), (2, 0.80), (4, 0.69), (8, 0.47)):
        a = int(frac * L)
        ok = exact_check(n - 1, L, d, k, w, a, s)  # rows inside the n-1 integral y-steps
        print(f"n=2^{lgn} L={L} d={d} k={k} w={w} s={s} a={a} (a/L={a/L:.3f}) exact={ok}")
