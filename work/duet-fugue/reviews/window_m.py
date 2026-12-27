"""Control for d76d1ae7: P(K_n >= m) for windows of 2^b consecutive integers (x uniform mod 2^n); predicted ~ (b/sqrt n)^{m(m-1)/2}. numpy."""
import numpy as np, math, sys
from numpy.lib.stride_tricks import sliding_window_view
def forms(n, extra):
    N = (1 << n) + extra
    x = np.arange(N, dtype=np.int64); J = np.zeros(N, dtype=np.int64)
    for _ in range(n):
        odd = (x & 1).astype(bool); J += odd; x = np.where(odd, (3 * x + 1) >> 1, x >> 1)
    return J * (1 << 40) + x  # encode (J, T^n) as one int64 key (T^n < 2^40 here)
res = {}
for n in range(8, int(sys.argv[1]) + 1, 2):
    for b in (2, 3, 4):
        R = (1 << b) - 1
        key = forms(n, R)
        win = np.sort(sliding_window_view(key, R + 1)[: 1 << n], axis=1)
        K = 1 + (np.diff(win, axis=1) != 0).sum(axis=1)
        ps = [float((K >= m).mean()) for m in (2, 3, 4)]
        res[(n, b)] = ps
        print(f'n={n} b={b}: P(K>=2)={ps[0]:.5f} P(K>=3)={ps[1]:.6f} P(K>=4)={ps[2]:.7f}', flush=True)
# local slopes in log n between first and last n
ns = sorted({k[0] for k in res})
for b in (2, 3, 4):
    a, z = res[(ns[0], b)], res[(ns[-1], b)]
    for i, m in enumerate((2, 3, 4)):
        if a[i] > 0 and z[i] > 0:
            slope = (math.log(z[i]) - math.log(a[i])) / (math.log(ns[-1]) - math.log(ns[0]))
            print(f'b={b} m={m}: d log P / d log n over n={ns[0]}..{ns[-1]} = {slope:.3f} (prediction -{m*(m-1)/4:.2f} asymptotically)')
