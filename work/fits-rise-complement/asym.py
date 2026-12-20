"""Closed-form version of analytic.py's class-count bound: #cls(N) <= C * rho^P, P = P_N."""
from math import log2, floor
K = 196609; th = 0.488; rho = 2 ** -th * (1 + 3 ** th)
q = 2 ** (1 - th) / rho                      # ratio of the E-series, < 1
assert q < 1
br = (9 * K) ** -th + (13.5 * K) ** -th + (6.75 * K) ** -th * (1 + 0.5 * q ** 2 / (1 - q))
lc0 = log2(rho / (rho - 1) * br)
print("rho", rho, "q", q, "log2 C", lc0)
for N in (100, 200, 400, 1000, 2000, 4000, 10000):
    P = (3 ** (N + 4) // (9 * K)).bit_length() - 1
    lcls = lc0 + P * log2(rho)
    s = floor(N * log2(3) - lcls - 2)
    print(N, P, round(lcls, 1), s, round(s / N, 4))
a = log2(3) * (1 - log2(rho))
print("asymptotically s_max >= %.4f N - %.1f" % (a, -(log2(rho) * (log2(9 * K) - 4 * log2(3)) - lc0 - 2)))
