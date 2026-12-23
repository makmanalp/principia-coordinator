"""Pandoro346: per-shape version of part 19's count (n-590d5e847e), float exploration.

For ONE count pair (S,K), part 19's chain with xi = 3 X Lambda / K (exact for that pair) gives
    #cycles at (S,K) with m >= X  <=  T(X; n, eta, tau, gam) / (K (e^{eta n xi} - e^{eta n gam}))
(needs xi > gam > c = gam - 0.586 tau > 0).  T is the DP of part 19 section 4; this is a float
port of our audit code work/p344-alfred-r19/bound19.py:T_upper (cross-checked on the 2^71 row).
Floats, not outward rounded: exploration only (Computed, not certified).
"""

from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 60
BETA = float(Decimal(3).ln() / Decimal(2).ln())
LN2D, LN3D = Decimal(2).ln(), Decimal(3).ln()


def fl(d: int) -> int:
    return math.floor(d * Decimal(3).ln() / Decimal(2).ln())


def log_T(X: float, eta: float, tau: float, gam: float, n: int = 42) -> float:
    """natural log of T (part 19 DP), computed with per-t log rescaling."""
    c = gam - 0.586 * tau
    assert c > 0
    I = 26 + math.ceil(n * (1 - gam) / tau)
    hmax = math.ceil(n * (BETA - 1))  # 25 for n=42
    J = I + hmax
    logs = []
    for t in range(n + 1):
        th0 = (0 - t) * BETA - fl(0 - t)
        V = [math.exp(-eta * tau * (h + th0)) if h <= I else 0.0 for h in range(J + 1)]
        scale = 0.0
        for j in range(n):
            if j == t:
                V = [V[0]] + [0.0] * J
            d = j - t
            f = fl(d)
            th = d * BETA - f
            W = [V[h] * math.exp(eta * 2.0 ** (-h - th)) for h in range(J + 1)]
            b = fl(d + 1) - f
            suf = [0.0] * (J + 2)
            for h in range(J, -1, -1):
                suf[h] = suf[h + 1] + W[h]
            V = [suf[max(0, g - b + 1)] if max(0, g - b + 1) <= J else 0.0 for g in range(J + 1)]
            mx = max(V)
            if mx > 1e200 or (0 < mx < 1e-200):
                V = [v / mx for v in V]
                scale += math.log(mx)
        if t == n:
            V = [V[0]] + [0.0] * J
        dn = n - t
        thn = dn * BETA - fl(dn)
        tot = 0.0
        for h in range(hmax + 1):
            if V[h] == 0:
                continue
            r = h + thn
            Cg = eta * n * c * 2 * 3.0**n / (X * 2.0**r)
            G = 1.0 / (-math.expm1(-Cg))
            tot += V[h] * math.exp(eta * tau * r) * G
        if tot > 0:
            logs.append(math.log(tot) + scale)
    m = max(logs)
    return m + math.log(sum(math.exp(v - m) for v in logs))


def log_count(S: int, K: int, X: float, eta: float, tau: float, gam: float, n: int = 42) -> float:
    lam = float(S * LN2D - K * LN3D)
    xi = 3 * X * lam / K
    if not xi > gam:
        return math.inf
    a, b = eta * n * xi, eta * n * gam
    logB = math.log(K) + a + math.log(-math.expm1(b - a))
    return log_T(X, eta, tau, gam, n) - logB


if __name__ == "__main__":
    X = 2.0**71
    print("check 2^71 row: T =", math.exp(log_T(X, 1.86, 0.29, 0.49)), "(note 1.078803e33)")
    sys.stdout.flush()
