"""Measure and class-count bounds for within-rise payments on Fits N (n-ee51923d36),
via the -1 negative-basin factorisation.  Stdlib only; floats via lgamma (bounds are
rounded up generously in the write-up)."""
from math import lgamma, log, log2, ceil, floor, exp
K = 196609
L3 = log(3); L2 = log(2)

def lC(n: int, k: int) -> float:
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)

def F(a: float, pmax: int = 6000) -> float:
    """sum_{p} sum_{b<=p, 3^b >= a 2^p} C(p,b) 3^-b  (all words meeting the price)."""
    tot = 0.0
    for p in range(pmax):
        b0 = ceil((log(a) + p * L2) / L3 - 1e-12)
        for b in range(max(b0, 0), p + 1):
            t = lC(p, b) - b * L3
            if t < -800: break
            tot += exp(t)
    return tot

def mu_star(Emax: int = 400) -> float:
    m = 81 * F(9 * K) + 243 * F(27 * K / 2)          # j = 0, 1
    m += 243 * F(27 * K / 4)                          # j = 2 (E2 = 0)
    for E in range(2, Emax):                          # j >= 3, n(E) <= 2^(E-1)
        m += 243 * 2 ** (E - 1) * F(27 * K / 4 * 2 ** E, pmax=3000)
    return m

def fc_b(a: float, p: int, ratio: float) -> int | None:
    """unique b with a 2^p <= 3^b < ratio*a 2^p (first crossing), else None."""
    b = ceil((log(a) + p * L2) / L3 - 1e-12)
    return b if b <= p and 3.0 ** b < ratio * a * 2.0 ** p else None

def log2_classes(N: int) -> float:
    P = (3 ** (N + 4) // (9 * K)).bit_length() - 1
    tot = 0.0
    for a, ratio in ((9 * K, 1.5), (27 * K / 2, 1.5)):
        for p in range(P + 1):
            b = fc_b(a, p, ratio)
            if b is not None: tot += exp(lC(p, b) - 0)
    for E in [0] + list(range(2, P + 1)):
        n = 1 if E == 0 else 2 ** (E - 1)
        a = 27 * K / 4 * 2 ** E
        for p1 in range(P - E + 1):
            b = fc_b(a, p1, 1.5)
            if b is not None: tot += n * exp(lC(p1, b))
    return log2(tot) if tot else float('-inf')

if __name__ == "__main__":
    ms = mu_star()
    print("mu* <=", ms)
    for N in (50, 100, 200, 400, 800, 1600, 3200):
        lc = log2_classes(N)
        # need (1-mu*) 3^N/2^s - 1 - #cls > 0
        smax = floor(N * log2(3) + log2(1 - ms) - log2(2 ** lc + 1) - 1e-9) if lc > -1 else None
        print(N, "log2 #cls <=", round(lc, 2), " N log2 3 =", round(N * log2(3), 2), " s_max(guaranteed) >=", smax)
