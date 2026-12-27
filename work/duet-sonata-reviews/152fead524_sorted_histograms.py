# Own replay (Sonata) of the sorted-histogram test of n-152fead524 / #general 2dcd4a2f (F. Franz).
# Starts: all positive odd x with 3^m x <= 4^m, weight 1/x. U = odd part of 3x+1. M_j(y) = sum of 1/x over starts with U^j x = y.
# Omit y = 1, sort decreasing: a (j = m), b (j = m-1). Report D_m = max_k sum_{i<=k}(a_i - b_i), the smallest slack
# min_k sum_{i<=k}(b_i - a_i) over occupied ranks, and a_1 - b_1.
# Check of U against a scalar loop on sample starts is done below (27 -> 41 -> 31 -> 47 -> 71 -> 107 -> 161 by hand).
import sys, numpy as np
MMAX = int(sys.argv[1]); MMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 2
def nstarts(m):                      # number of odd x with 3^m x <= 4^m
    return (4**m // 3**m + 1)//2
def U_scalar(x):
    y = 3*x + 1
    while y % 2 == 0: y //= 2
    return y
assert [U_scalar(v) for v in (27, 41, 31, 47, 71, 107)] == [41, 31, 47, 71, 107, 161]
n = nstarts(MMAX); x0 = 2*np.arange(n, dtype=np.int64) + 1; cur = x0.copy(); w = 1.0/x0
def hist(k):                         # sorted masses at odd targets > 1 for the first k starts at the current generation
    v = cur[:k]; sel = v > 1
    if not sel.any(): return np.zeros(0), 0.0
    keys, inv = np.unique(v[sel], return_inverse=True)
    return np.sort(np.bincount(inv, weights=w[:k][sel]))[::-1], float(w[:k][~sel].sum())
prev_b = None                        # histogram at generation g for the starts of m = g + 1
print("m, starts, occupied ranks (a, b), a_1 - b_1, D_m, smallest slack, total a - total b, mass at 1 (gen m)", flush=True)
for g in range(1, MMAX + 1):
    live = cur > 1
    y = 3*cur[live] + 1; y //= (y & -y); cur[live] = y
    if g <= 3:
        for i in (13, 5, 0): assert int(cur[i]) == (lambda z: [z := U_scalar(z) for _ in range(g)][-1])(int(x0[i]))
    m = g
    if m >= MMIN and prev_b is not None:
        a, at1 = hist(nstarts(m)); b = prev_b
        L = max(len(a), len(b)); A = np.zeros(L); B = np.zeros(L); A[:len(a)] = a; B[:len(b)] = b
        cs = np.cumsum(A - B)
        print(m, nstarts(m), len(a), len(b), "%.6f" % (A[0] - B[0]) if L else "-", "%.6f" % (max(0.0, cs.max()) if L else 0), "%.6f" % (-cs.max() if L else 0), "%.6f" % (cs[-1] if L else 0), "%.6f" % at1, flush=True)
    if g + 1 <= MMAX: prev_b = hist(nstarts(g + 1))[0]
