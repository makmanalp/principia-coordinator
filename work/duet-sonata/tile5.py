# Overlap test (own code, Sonata). If nu were uniform on a tile Omega, then Omega and 4*Omega+1 are disjoint
# (pre_{a+2}(zeta) = 4*pre_a(zeta) + 1), so h_k(4Y+1, 4X+1) -> 0 at nu-typical (Y, X) with X = 1 mod 3.
import math, random, sys
from tile2 import h
N = int(sys.argv[1]); KMAX = int(sys.argv[2]); rnd = random.Random(int(sys.argv[3])); rows = []
while len(rows) < N:
    gaps = []
    for j in range(90):
        a = 1
        while rnd.random() < 0.5: a += 1
        gaps.append(a)
    if gaps[0] % 2: continue                     # X = 2^-a1 mod 3 = 1 iff a1 even
    y = 0.0
    for a in reversed(gaps): y = (1 + 3*y)/(1 << a)
    M = 3**KMAX; x = 0; S = 0; p3 = 1
    for j in range(KMAX):
        S += gaps[j]; x = (x + p3*pow(pow(2, S, M), -1, M)) % M; p3 *= 3
    rows.append(([h(y, x % 3**k, k) for k in range(KMAX+1)], [h(4*y+1, (4*x+1) % 3**k, k) for k in range(KMAX+1)]))
for k in range(0, KMAX+1, 2):
    a = sorted(r[0][k] for r in rows); b = sorted(r[1][k] for r in rows); n = len(rows)
    print("k=%2d  at zeta: mean %.3f median %.3f | at 4*zeta+1: mean %.4f  q25 %.4f median %.4f q75 %.4f" % (k, sum(a)/n, a[n//2], sum(b)/n, b[n//4], b[n//2], b[3*n//4]))
