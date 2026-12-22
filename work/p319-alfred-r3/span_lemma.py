"""Min over n-cycles sigma on n distinct integers T of span_i (t_{sigma i} - rho t_i).
Conjecture tested: min = n-1+rho for 0<rho<1.  Stdlib, exhaustive on T subset {0..Mx}."""
from fractions import Fraction as F
from itertools import combinations, permutations
import sys

def ncycles(n):
    # all cyclic permutations of range(n) as maps
    for p in permutations(range(1, n)):
        order = (0,) + p
        sig = [0]*n
        for k in range(n):
            sig[order[k]] = order[(k+1) % n]
        yield sig

def minspan(n, Mx, rho):
    best = None
    cyc = list(ncycles(n))
    for T in combinations(range(Mx+1), n):
        if T[0] != 0: continue
        for sig in cyc:
            c = [T[sig[i]] - rho*T[i] for i in range(n)]
            s = max(c) - min(c)
            if best is None or s < best[0]:
                best = (s, T, sig)
    return best

for n in range(2, 7):
    for rho in [F(1,10), F(1,2), F(9,10), F(99,100)]:
        Mx = n + 3 if n <= 5 else n + 1
        b = minspan(n, Mx, rho)
        ok = b[0] == n - 1 + rho
        print(n, rho, "min", b[0], "n-1+rho", n-1+rho, "EQUAL" if ok else "DIFF", b[1], b[2])
        sys.stdout.flush()
