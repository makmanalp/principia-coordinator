"""Replay of n-b916a87297 section 7 suffix check and constants (own stdlib code)."""
from fractions import Fraction as Fr
from math import log2
print('weighted exponent', log2(2.5) + .6*log2(2/3), '< .971')
print('case1', .974*.0204, 'case2', .000146 + .974*.020156, ' climb', .00035/log2(1.5))
def v2(n): return (n & -n).bit_length() - 1
cases = nonempty = bad = 0
for x0 in range(1, 2048, 2):
    xs = [x0]; es = []
    x = x0
    for _ in range(18):
        y = 3*x + 1; e = v2(y); x = y >> e; xs.append(x); es.append(e)
    for B in [2**k for k in range(1, 11)]:
        for n in range(1, 19):
            idx = [i for i in range(n) if xs[i] <= B]
            if not idx: continue
            cases += 1
            i = idx[-1]; z = xs[i+1]; a = n - (i+1)
            if a >= 1: nonempty += 1
            r = Fr(2**sum(es[i+1:n]) * xs[n], 3**a * z)
            if not (1 <= r <= (1 + Fr(1, 3*B))**a): bad += 1
print('cases', cases, 'nonempty suffixes', nonempty, 'failures', bad)
