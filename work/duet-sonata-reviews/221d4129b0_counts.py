# Replay of the two finite counts in n-221d4129b0 (A. Rossi). Own code (Sonata), exact integers.
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
# (a) predecessor counts of the shortcut map: a_0 = 1, a_{i+1}(v) = a_i(2v) + [v = 2 mod 3] a_i((2v-1)/3); depends on v mod 3^i
@lru_cache(maxsize=None)
def a(i, r):                      # r = v mod 3^i
    if i == 0: return 1
    mod = 3**i
    tot = a(i-1, (2*r) % 3**(i-1))
    if r % 3 == 2:
        # (2v-1)/3 mod 3^(i-1) for v = r mod 3^i
        tot += a(i-1, ((2*r - 1)//3) % 3**(i-1))
    return tot
maxima = [max(a(i, r) for r in range(3**i)) for i in range(12)]
print("predecessor maxima through depth 11:", maxima, " (note: 1,2,3,5,7,10,14,20,26,36,48,64)")
# brute-force cross-check at depth 6 on actual integers
def preds(v, k):
    S = {v}
    for _ in range(k):
        N = set()
        for u in S:
            N.add(2*u)
            if u % 3 == 2: N.add((2*u - 1)//3)
        S = N
    return len(S)
print("direct enumeration, max over v < 3^7 of 6-step predecessors:", max(preds(v, 6) for v in range(1, 3**7)), " max of 11-step over v < 3^11 sample:", max(preds(v, 11) for v in range(1, 3**11, 97)))
# (b) clock count: slope 6809/4296, 4096 letters, 4095 updates, all 4296 phases
assert 1054*3631 - 5755*665 in (1, -1) and 1054 + 5755 == 6809 and 665 + 3631 == 4296
best = (0, -1)
for ph in range(4296):
    x, y, z = 1, 1, 1
    for j in range(4095):
        b = (ph + 6809*(j+1))//4296 - (ph + 6809*j)//4296
        if b == 1: x, y, z = x, x + y, x + y + z
        else: x, y, z = x + y, x + y + z, x + y + z
    U = x + y + z
    if U > best[0]: best = (U, ph)
U, ph = best
print("clock count: max final sum at phase index", ph, "(note: 3382);  U^65 < 3^(46*4096):", U**65 < 3**(46*4096))
import math
print("log3(U)/4096 = %.6f vs 46/65 = %.6f" % (math.log(U)/math.log(3)/4096, 46/65))
nu = 46/65
print("inequalities: %.5f < %.5f ; %.5f < %.5f ; %.5f < .9995 ; %.5f < %.5f" % (1+.030+.005+17/11*.05, 1.408-.29, .555221*(2.00001-.40)+.030+.005+17/11*.05, 1.408-.40, 1.39*nu+.010+.002, .010+.003+.015+.005+17/11*.05, (1-nu)*.39))
