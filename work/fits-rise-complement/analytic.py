"""Analytic (Chernoff-type) bounds: paid measure mu_N and class count #cls(N) for within-rise
first-crossing payments at budget P_N, using the -1 basin factorisation (n(E) <= 2^(E-1): odd y2 in [-2^E,-3])."""
from math import log2, floor, log
K = 196609
def geo(r: float, M: int) -> float:          # sum_{p=0}^{M} r^p, r>1
    return (r ** (M + 1) - 1) / (r - 1)
# measure: indicator[3^b >= a 2^p] <= (3^b/(a 2^p))^t, t = 3/2  ->  F(a) <= a^-t / (1 - g), g = 2^-t (1+3^(t-1))
t = 1.5; g = 2 ** -t * (1 + 3 ** (t - 1)); assert g < 1
Fb = lambda a: a ** -t / (1 - g)
mu = 81 * Fb(9 * K) + 243 * Fb(27 * K / 2) + 243 * Fb(27 * K / 4) \
     + sum(243 * 2 ** (E - 1) * Fb(27 * K / 4 * 2 ** E) for E in range(2, 900))
print("analytic mu_N <=", mu)
# class count: first-crossing words satisfy 3^b >= a 2^p, so 1 <= (3^b/(a 2^p))^th; th chosen to minimise rate
th = 0.488; rho = 2 ** -th * (1 + 3 ** th)
print("rate rho =", rho, "log2 rho =", log2(rho), "  (log2 3 =", log2(3), ")")
def cls(N: int) -> float:
    P = (3 ** (N + 4) // (9 * K)).bit_length() - 1
    c = (9 * K) ** -th * geo(rho, P) + (27 * K / 2) ** -th * geo(rho, P) + (27 * K / 4) ** -th * geo(rho, P)
    c += sum(2.0 ** (E - 1 - th * E) * (27 * K / 4) ** -th * geo(rho, P - E) for E in range(2, P + 1))
    return c
for N in (50, 100, 200, 400, 1000, 2000, 4000):
    c = cls(N)
    s = floor(N * log2(3) + log2(1 - mu) - log2(1 + c) - 1e-9)
    print(N, "log2 #cls <=", round(log2(c), 2), " guaranteed s_max >=", s, " ratio", round(s / N, 4))
