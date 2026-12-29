# Sanity scan (Sonata) for the finite theorem of supplement F: along x_i = T^i x_0 with x_i >= x_0 for i <= W (W = last such date
# before the first drop), mark every position covered by a parity block of length ell = ceil(eps n) that has an earlier identical
# copy in the window; L = number of marked positions. Claim (asymptotic, ineffective): theta L <= n + alpha W + o(n), n = floor(log2 x0).
# The o(n) is unknown, so this cannot confirm the theorem; it can only show whether theta L - n - alpha W grows like n.
import math, sys
import numpy as np
theta = math.log2(3); alpha = theta - 1
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def excess(x0, eps):
    n = x0.bit_length() - 1; x = x0; w = []
    while True:
        w.append(x & 1); x = T(x)
        if x < x0: break
        if len(w) > 5000: return None
    W = len(w) - 1                      # x_i >= x_0 for 0 <= i <= W; letters w[0..W]  (w[W] is the step that drops)
    word = "".join(map(str, w[:W])); ell = max(2, math.ceil(eps*n))
    seen = {}; marked = [False]*len(word)
    for p in range(0, len(word) - ell + 1):
        blk = word[p:p + ell]
        if blk in seen:
            for t in range(p, p + ell): marked[t] = True
        else: seen[blk] = p
    L = sum(marked)
    return n, W, L, theta*L - n - alpha*W
def stop_ok(x0, k):                      # survives at least k steps
    x = x0
    for _ in range(k):
        x = T(x)
        if x < x0: return False
    return True
for eps in (0.5, 0.25):
    best = {}
    for x0 in range(3, 1 << 21, 2):
        n = x0.bit_length() - 1
        if not stop_ok(x0, n): continue
        r = excess(x0, eps)
        if r is None: continue
        n, W, L, e = r
        if n not in best or e > best[n][0]: best[n] = (e, x0, W, L)
    print("eps = %.2f: for each n, the largest theta L - n - alpha W among odd x0 with n+1 bits surviving at least n steps: (n, excess, excess/n, x0, W, L)" % eps)
    for n in sorted(best):
        if n >= 8: print("   %2d  %7.2f  %6.3f  %8d  %4d  %4d" % (n, best[n][0], best[n][0]/n, best[n][1], best[n][2], best[n][3]))
