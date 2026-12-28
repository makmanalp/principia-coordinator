"""Replay of n-09f5ee3c96 numbers at k=19 (own code, numpy)."""
import numpy as np
from math import log, floor
k = 19
t = floor(3*(k+1)*log(2)/log(4/3))
n = np.arange(2**k, 2**(k+1), dtype=np.int64)
x = np.concatenate([2*n, 2*n+1]); sgn = np.concatenate([np.ones_like(n), -np.ones_like(n)])
LIM = 1 << 24
acc = np.zeros(LIM, dtype=np.int64)
big = {}
for i in range(t+1):
    m = x < LIM
    acc += np.bincount(x[m], weights=sgn[m], minlength=LIM).astype(np.int64)
    if (~m).any():
        u, inv = np.unique(x[~m], return_inverse=True)
        w = np.bincount(inv, weights=sgn[~m])
        for val, ww in zip(u.tolist(), w.tolist()):
            if ww: big[val] = big.get(val, 0) + int(ww)
    x = np.where(x % 2 == 0, x // 2, 3*x + 1)
A = acc / 2**k
bigmax = max((abs(v) for v in big.values()), default=0) / 2**k
print('t', t, ' max |entry| above 2^24:', bigmax)
pos = np.sort(A[A > 0])[::-1]
def away(arr): 
    a = arr.copy(); a[[1, 2, 4]] = 0; return a
Aw = away(A)
posw = np.sort(Aw[Aw > 0])[::-1]
print('L_k(N)        =', pos[:k].sum())
print('L_k(away)     =', posw[:k].sum())
print('sum (A-1/k)+ away =', np.clip(Aw - 1/k, 0, None).sum())
print('W = ln6/ln(4/3) =', log(6)/log(4/3))
print('top away entries', [(int(z), round(float(Aw[z]), 4)) for z in np.argsort(-Aw)[:8]])
