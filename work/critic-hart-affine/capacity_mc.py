#!/usr/bin/env python3
"""Monte Carlo for H(h,c) = lim E|m_j| and Pr(tau > j) on the relation chain (same update as capacity.py),
fixed seed, stdlib only. Usage: capacity_mc.py h c depth samples"""
import sys, random
h, c, depth, N = map(int, sys.argv[1:5])
rng = random.Random(20261215)
marks = [j for j in (16, 24, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536) if j <= depth]
P3 = [3 ** i for i in range(4000)]
sumM = {j: 0 for j in marks}; surv = {j: 0 for j in marks}
for _ in range(N):
    m, b = h, c
    bits = rng.getrandbits(depth)
    for j in range(1, depth + 1):
        if m == 0 and b == 0:
            break
        a = bits & 1; bits >>= 1
        cc = (a + b) & 1
        m2 = m + cc - a
        if m2 >= 0:
            b = ((3 * b if cc else b) + cc - (P3[m2] if a else 0)) >> 1
            m = m2
        else:
            b = (1 - 3 * b) >> 1; m = 1
        if j in sumM:
            sumM[j] += m; surv[j] += 1
    # absorbed paths contribute m = 0 and no survival at later marks
for j in marks:
    print("(h,c)=(%d,%d) j=%4d  E|m_j|=%.3f  Pr(tau>j)=%.4f  sqrt(j)Pr=%.3f   [%d samples]" % (h, c, j, sumM[j] / N, surv[j] / N, j ** 0.5 * surv[j] / N, N))
