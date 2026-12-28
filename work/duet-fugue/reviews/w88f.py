"""Replay of n-88f1715936 finite check: K=t=19, b=12 winners among survivors (own code, numpy)."""
import numpy as np
from math import log
def T(x): return (3*x+1)//2 if x & 1 else x//2
K = t = 19; b = 12
surv = {}
for x in range(2**K, 2**(K+1)):
    y = x; a = 0; ok = True
    for s in range(1, t+1):
        a += y & 1; y = T(y)
        if 3**a <= 2**s: ok = False
    if a == b and ok: surv[x] = y
Y = np.array(sorted(set(surv.values())), dtype=np.int64)
gx = 3**b / 2**t
Zmax = int(max(surv.values()) / gx) + 2
z0 = np.arange(1, Zmax+1, dtype=np.int64)
z = z0.copy(); a = np.zeros_like(z)
best = {}   # y -> (logain, z0)  (exact compare via (a,L))
alive = np.ones_like(z, dtype=bool)
for L in range(1, 1200):
    odd = (z & 1) == 1
    a = a + odd
    z = np.where(odd, (3*z + 1)//2, z//2)
    hit = np.isin(z, Y) & alive
    if hit.any():
        idx = np.nonzero(hit)[0]
        for i in idx.tolist():
            yv = int(z[i]); ai = int(a[i])
            key = (ai*log(3) - L*log(2), -int(z0[i]), ai, L)
            if yv not in best or key > best[yv]: best[yv] = key
    alive &= z > 2
    if not alive.any(): break
print('steps used', L, 'Zmax', Zmax)
winners = 0
for x, y in surv.items():
    gainx = (b*log(3) - t*log(2), -x)
    bk = best.get(y)
    # x itself appears in the scan (x <= Zmax? x < y/gx roughly); compare
    if bk is None or (bk[0], bk[1]) <= gainx or (abs(bk[0]-gainx[0]) < 1e-12 and -bk[1] >= x):
        winners += 1
print('survivors', len(surv), 'winners', winners)
