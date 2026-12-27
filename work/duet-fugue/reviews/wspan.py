"""Control for 046b2b2e: W(R) = E_{x mod 2^{Cb}} [max_j J_{Cb}(x+j) - min_j J_{Cb}(x+j)], 0<=j<=R, R = 2^b - 1. numpy, exact integers."""
import numpy as np, sys
def J_all(n, extra):
    N = (1 << n) + extra
    x = np.arange(N, dtype=np.int64); J = np.zeros(N, dtype=np.int64)
    # work mod 2^n is not enough for parity of later steps; use exact big values: values grow ~ (3/2)^n * x < 2^63 for n<=24
    for _ in range(n):
        odd = (x & 1).astype(bool)
        J += odd
        x = np.where(odd, (3 * x + 1) >> 1, x >> 1)
    return J
for C in (2, 3, 4):
    for b in range(1, 8):
        n = C * b
        if n > 24: continue
        R = (1 << b) - 1
        J = J_all(n, R)
        from numpy.lib.stride_tricks import sliding_window_view
        win = sliding_window_view(J, R + 1)[: 1 << n]
        W = float((win.max(axis=1) - win.min(axis=1)).mean())
        print(f'C={C} b={b} n={n}: W={W:.4f}  W/b={W/b:.4f}  (claim b <= W <= Cb)', flush=True)
