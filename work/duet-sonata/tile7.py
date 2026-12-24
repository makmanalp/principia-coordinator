# Is the coding injective? (own code, Sonata)  Posterior weight of the TRUE first gap a_1 given the point zeta = (Y, X),
# computed at 3-adic level k:  p_k = h_{k-1}(pre_{a1} zeta) / h_k(zeta).  Injective coding <=> p_k -> 1 a.s.
import math, random, sys
from tile2 import h
N = int(sys.argv[1]); KMAX = int(sys.argv[2]); rnd = random.Random(int(sys.argv[3]))
ks = list(range(2, KMAX+1, 2)); acc = {k: [] for k in ks}
for _ in range(N):
    gaps = []
    for j in range(90):
        a = 1
        while rnd.random() < 0.5: a += 1
        gaps.append(a)
    y = 0.0
    for a in reversed(gaps): y = (1 + 3*y)/(1 << a)
    M = 3**KMAX; x = 0; S = 0; p3 = 1
    for j in range(KMAX):
        S += gaps[j]; x = (x + p3*pow(pow(2, S, M), -1, M)) % M; p3 *= 3
    a1 = gaps[0]; y1 = ((1 << a1)*y - 1)/3; x1 = (((1 << a1)*x - 1)//3)
    for k in ks:
        tot = h(y, x % 3**k, k)
        if tot > 0: acc[k].append(h(y1, x1 % 3**(k-1), k-1)/tot)
for k in ks:
    v = sorted(acc[k]); n = len(v)
    print("k=%2d  mean posterior of the true gap %.4f   q10 %.3f q25 %.3f median %.3f   P(p_k < 0.5) = %.3f" % (k, sum(v)/n, v[n//10], v[n//4], v[n//2], sum(1 for t in v if t < 0.5)/n))
