"""Exact Fraction values of the 3x+5 Delta on the 5/3 line, split by terminal cycle, at l=1,2 (needs J=9)."""
import sys, time
sys.path.insert(0, sys.argv[1])
from dcore import levels, I_and_parity, step
from fractions import Fraction
d = 5; J = int(sys.argv[2])
cyc = {}
for name, x0 in (("c1", 1), ("c5", 5), ("c19", 19), ("c23", 23)):
    x = x0
    while True:
        cyc[x] = name; x = step(x, d)
        if x == x0: break
t0 = time.time()
g = levels(d, J, 'frac')
print("levels done", round(time.time() - t0, 1), "s", file=sys.stderr)
def Dsplit(N, m):
    out = {}
    for j in range(1, N + 1):
        for y, v in g[j].items():
            x = y; odd = 0
            for _ in range(m):
                if x % 2: odd += 1
                x = step(x, d)
            if x % 2 and odd == N - j:
                c = cyc.get(x, "other"); out[c] = out.get(c, Fraction(0)) + v
    return out
for dd in (4, 5):
    for l in (1, 2):
        N, m = 3 * l, 5 * l - dd
        if N + 3 > J or m < 1: continue
        a, b = Dsplit(N + 3, m + 6), Dsplit(N, m)
        for c in sorted(set(a) | set(b)):
            diff = a.get(c, 0) - b.get(c, 0)
            if diff:
                den = diff.denominator; v2 = (den & -den).bit_length() - 1
                print(f"d={dd} l={l} {c}: Delta part = {diff} ~ {float(diff):.10f}  (2-power in denominator: 2^{v2})")
