"""Pages 6-8 check (3x+1): D(N,m) mod 2^r from the finite list built by c -> 3c - 2^(1+bitlength c)
versus the residue of D(N,m) from dtab (independent levels method). Also counts pairs (i,s) vs bound (10)."""
import sys
from collections import defaultdict
from math import log
path, J, rmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
res = defaultdict(int)
for line in open(path):
    N, m, c, v, r = line.split(); res[(int(N), int(m))] = (res[(int(N), int(m))] + int(r, 16)) % 2**64
def step(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def plist(r):
    coef = defaultdict(lambda: defaultdict(int))  # (i,s) -> degree -> coefficient
    for s in range(2, r):
        for c0 in range(1 + (1 << s), 1 << (r - 2), 1 << s):
            c = c0; e1 = 1 + c.bit_length(); i = 0
            while True:
                e = 1 + c.bit_length()
                if e < s: break
                c2 = 3 * c - (1 << e)
                if c2 <= 0: break
                c = c2; i += 1
                if 3 * c < (1 << s):
                    w = c; zz = 3 ** i - w
                    if zz > 0 and zz % (1 << s) == 0:
                        z = zz >> s
                        if z % 2 and z % 3: coef[(i, s)][e1] += (-1) ** i
    return coef
bad = tot = 0
for r in range(4, rmax + 1):
    coef = plist(r)
    for N in range(1, J + 1):
        for m in range(int(log(3, 2) * N) + 1, 2 * N + 2):
            val = 0
            for (i, s), cd in coef.items():
                if i >= N or s >= m: continue
                z = (3 ** i - ((3 ** i) % (1 << s))) >> s
                x = z; odd = 0
                for _ in range(m - s):
                    odd += x & 1; x = step(x)
                if odd == N - i and x & 1:
                    val += sum(cf << dg for dg, cf in cd.items())
            tot += 1
            if (val - res[(N, m)]) % (1 << r): bad += 1
    npairs = len(coef)
    print(f"r={r}: pairs (i,s) with nonzero coefficients = {npairs}, bound-(10) style r^3 = {r**3}")
print(f"compared {tot} (N,m,r) triples, N<={J}, rho*N<m<=2N+1: mismatches mod 2^r = {bad}")
