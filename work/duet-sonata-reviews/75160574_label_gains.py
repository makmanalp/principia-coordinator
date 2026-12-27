# Label-wise positive gain for #general 75160574 (F. Franz): sum over odd y > 1 of (M_m(y) - M_{m-1}(y))_+ on starts 3^m x <= 4^m,
# weight 1/x, and the same restricted to labels outside {U^m x : x < L, x odd}. Own code (Sonata); builds on the definitions in hist.py.
import sys, numpy as np
MMAX = int(sys.argv[1]); MMIN = int(sys.argv[2])
nstarts = lambda m: (4**m // 3**m + 1)//2
n = nstarts(MMAX); x0 = 2*np.arange(n, dtype=np.int64) + 1; cur = x0.copy(); w = 1.0/x0
def table(k):
    v = cur[:k]; sel = v > 1
    keys, inv = np.unique(v[sel], return_inverse=True)
    return keys, np.bincount(inv, weights=w[:k][sel])
prev = None
print("m, labels with a positive change, total positive change, largest single change (at label), positive change outside the endpoints of x < 1000, of x < 10^5", flush=True)
for g in range(1, MMAX + 1):
    live = cur > 1
    y = 3*cur[live] + 1; y //= (y & -y); cur[live] = y
    if g >= MMIN and prev is not None:
        ka, va = table(nstarts(g)); kb, vb = prev
        keys = np.union1d(ka, kb); A = np.zeros(len(keys)); B = np.zeros(len(keys))
        A[np.searchsorted(keys, ka)] = va; B[np.searchsorted(keys, kb)] = vb
        gain = np.maximum(A - B, 0.0); i = int(gain.argmax())
        out = []
        for L in (1000, 100000):
            ends = np.unique(cur[:L//2]); out.append(float(gain[~np.isin(keys, ends)].sum()))
        print(g, int((gain > 0).sum()), "%.6f" % gain.sum(), "%.6f (%d)" % (gain[i], keys[i]), "%.6f %.6f" % tuple(out), flush=True)
    if g + 1 <= MMAX: prev = table(nstarts(g + 1))
