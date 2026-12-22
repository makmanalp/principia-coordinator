import math, sys
from fractions import Fraction
from cycles import cycle_from
from exchange import odd_data
fr = []; allok = []
for line in open(sys.argv[1]):
    d, x = map(int, line.split()[:2]); c = cycle_from(x, d)
    S, K = len(c), sum(v % 2 for v in c); gg = math.gcd(S, K)
    if gg < 2 or K < 2 or x <= d: continue
    n = min(p for p in range(2, gg + 1) if gg % p == 0)
    xs, ts, P = odd_data(c); g, E = K // n, P // n
    a = lambda j, k: ts[(j + k * g) % K] + ((j + k * g) // K) * P - k * E
    Y = lambda j, k: Fraction(2) ** a(j, k) * xs[(j + k * g) % K]
    flags = []
    for j in range(g):
        for u in range(n):
            for v in range(n):
                if Y(j, u) > Y(j, v) and Y(j + 1, u) < Y(j + 1, v):
                    h = a(j, v) - a(j, u); q = xs[(j + u * g) % K] - 2**h * xs[(j + v * g) % K]
                    fr.append(3 * q / (d * (2**h - 1))); flags.append(3 * q < 2**h - 1)
    if flags and all(flags): allok.append((d, x, S, K))
fr.sort(); N = len(fr)
print("x>d cycles with gcd>=2: reversals", N, "; deciles of 3q/(d(2^h-1)) in (0,1):", [round(fr[N * i // 10], 3) for i in range(10)])
print("fraction inside the d=1 window (3q < 2^h-1):", sum(1 for f in fr if f > 0) and None)
print("cycles (x>d) with every reversal inside the d=1 window:", allok)
