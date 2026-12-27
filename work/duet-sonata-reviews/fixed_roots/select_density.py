# In the 3x-1 model: how often do the two arms x and 3x+1 arrive below 2^(k/2) at different places, and how are the
# roots distributed on that set? Own code (Sonata), numpy.
import numpy as np, math, sys
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
limit = 1 << 14                      # root table for small numbers
root = np.zeros(limit, dtype=np.int8)
cycles = {1: (1,), 2: (5, 7, 10), 3: (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)}
for c, cyc in cycles.items():
    for v in cyc: root[v] = c
T = lambda x: x//2 if x % 2 == 0 else (3*x - 1)//2
for x in range(1, limit):
    if root[x]: continue
    path = []; y = x
    while y >= limit or root[y] == 0: path.append(y); y = T(y)
    for v in path:
        if v < limit: root[v] = root[y]
def first_entry(x, R):
    x = x.copy(); done = x <= R
    while not done.all():
        act = ~done; v = x[act]
        v = np.where(v % 2 == 0, v//2, (3*v - 1)//2)
        x[act] = v; done = x <= R
    return x
print(" k   s_k = fraction with distinct first entries <= 2^(k/2)   s_k*sqrt(k)   crossing c_k   c_k/s_k   1 - sum a_i^2 on S   max |joint - product| on S")
for k in range(16, KMAX + 1, 2):   # the 17-cycle has largest element 136, so the cutoff 2^(k/2) must be at least 256
    lo, hi = 1 << k, 1 << (k+1); R = 1 << (k//2)
    xs = np.arange(lo, hi, dtype=np.int64)
    e1 = first_entry(xs, R); e2 = first_entry(3*xs + 1, R)
    S = e1 != e2
    r1 = root[e1]; r2 = root[e2]                      # R <= 2^12 < limit
    s = float(S.mean()); c = float((r1 != r2).mean())
    J = np.zeros((3, 3))
    for i in (1, 2, 3):
        for j in (1, 2, 3): J[i-1, j-1] = float(((r1 == i) & (r2 == j) & S).sum())/max(1, int(S.sum()))
    p, q = J.sum(axis=1), J.sum(axis=0)
    print("%2d   %.5f   %.4f   %.5f   %.4f   %.4f   %.4f" % (k, s, s*math.sqrt(k), c, c/s, 1 - float((p*q).sum()), float(np.abs(J - np.outer(p, q)).max())))
