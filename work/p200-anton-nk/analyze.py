"""Pandoro200: ratios, cap comparison and extrapolations from out_layers_k30.txt (stdlib)."""

import math
import sys

H = lambda p: -p * math.log(p) - (1 - p) * math.log(1 - p)  # noqa: E731
lo, hi = 0.5, 0.7
for _ in range(200):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if H(mid) > mid * math.log(3) else (lo, mid)
PSTAR = lo
RATE = 3**PSTAR

rows = [list(map(int, line.split())) for line in open(sys.argv[1])]
N = {r[0]: r[1] for r in rows}
L = {r[0]: r[2:] for r in rows}
cap = {k: 1 + sum(min(math.comb(k, t), 2 * 3 ** (t - 1)) for t in range(1, k + 1)) for k in N}
print(f"p* = {PSTAR:.10f}, 3^p* = {RATE:.7f}")
print("k N_k N_k/N_{k-1} N_k^(1/k) cap_k cap/cap_{k-1} N_k/cap_k peak_t fill_at_peak")
for k in sorted(N):
    rn = N[k] / N[k - 1] if k - 1 in N else float("nan")
    rc = cap[k] / cap[k - 1] if k - 1 in cap else float("nan")
    tpk = max(range(k + 1), key=lambda t: L[k][t])
    c_t = 1 if tpk == 0 else min(math.comb(k, tpk), 2 * 3 ** (tpk - 1))
    print(f"{k} {N[k]} {rn:.5f} {N[k] ** (1 / k):.5f} {cap[k]} {rc:.5f} {N[k] / cap[k]:.4f} {tpk} {L[k][tpk] / c_t:.4f}")


def lstsq(xs: list[list[float]], ys: list[float]) -> list[float]:
    m = len(xs[0])
    A = [[sum(x[i] * x[j] for x in xs) for j in range(m)] for i in range(m)]
    b = [sum(x[i] * y for x, y in zip(xs, ys)) for i in range(m)]
    for i in range(m):  # Gauss-Jordan
        p = max(range(i, m), key=lambda r: abs(A[r][i]))
        A[i], A[p], b[i], b[p] = A[p], A[i], b[p], b[i]
        for r in range(m):
            if r != i:
                f = A[r][i] / A[i][i]
                A[r] = [a - f * c for a, c in zip(A[r], A[i])]
                b[r] -= f * b[i]
    return [b[i] / A[i][i] for i in range(m)]


print("\n# fits of log X_k = a k + b log k + c (+ d/k); exp(a) should be 3^p* =", f"{RATE:.5f}")
for name, X in (("N_k", N), ("cap_k", cap)):
    for k0, k1 in ((10, 22), (14, 30), (18, 30), (22, 30)):
        ks = [k for k in sorted(X) if k0 <= k <= k1]
        if len(ks) < 5:
            continue
        a3 = lstsq([[k, math.log(k), 1.0] for k in ks], [math.log(X[k]) for k in ks])
        a4 = lstsq([[k, math.log(k), 1.0, 1 / k] for k in ks], [math.log(X[k]) for k in ks])
        print(f"{name} k={k0}..{k1}: 3-param exp(a)={math.exp(a3[0]):.5f} b={a3[1]:.3f} | 4-param exp(a)={math.exp(a4[0]):.5f} b={a4[1]:.3f}")

print("\n# Richardson on ratios q_k = X_k/X_{k-1}, assuming q_k = A + B/k + C/k^2")
for name, X in (("N_k", N), ("cap_k", cap)):
    q = {k: X[k] / X[k - 1] for k in X if k - 1 in X}
    out = []
    for k in sorted(q):
        if k - 2 in q and k >= 12:
            r1 = lambda j: (j * q[j] - (j - 1) * q[j - 1])  # noqa: E731  kills B/k
            r2 = ((k) ** 2 * q[k] - 2 * (k - 1) ** 2 * q[k - 1] + (k - 2) ** 2 * q[k - 2]) / 2  # kills B/k, C/k^2
            out.append(f"{k}:{r1(k):.4f}/{r2:.4f}")
    print(name, " ".join(out[-10:]))
