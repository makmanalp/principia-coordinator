"""Pandoro340: check the tight bound V (ubounds.py docstring) on small laps, with theta_i in place of (R-1)/K."""

from __future__ import annotations

import random
from decimal import Decimal
from fractions import Fraction as Fr

from ident import LN2, LN3, dec, lap


def vbound(S: int, K: int, i: int, m: int, n: int) -> Decimal:
    lam = S * LN2 - K * LN3
    z = (m * LN2 - n * lam) / K
    A = (z.exp() - 1) / (lam.exp() - 1)
    ti = Decimal(i * S % K) / K
    g = lambda N: sum((-LN2 * k / K).exp() for k in range(N))  # noqa: E731
    return 2 * (LN2 * ti).exp() * (lam.exp() * A * g(K) + (z + n * lam / K).exp() * g(n)) / 3


def main() -> None:
    rng = random.Random(3402)
    ok = tot = 0
    tightest = Decimal(0)
    for S, K in [(8, 5), (13, 8), (27, 17), (35, 22), (46, 29), (65, 41)]:
        q = pow(S, -1, K)
        for trial in range(3):
            f = [Fr(2)] * K if trial == 0 else [Fr(rng.randint(1, 2000), 1000) for _ in range(K)]
            Y = lap(S, K, f)
            for m in range(1, min(12, K - 1) + 1):
                n = m * q % K
                for i in range(K):
                    if (i * S % K) + m < K:
                        tot += 1
                        d0, v = dec(Y[(i + n) % K] - Y[i]), vbound(S, K, i, m, n)
                        ok += d0 < v
                        tightest = max(tightest, d0 / v)
    print(f"tight bound V(theta_i): D0 < V in {ok}/{tot}; max D0/V = {tightest:.6f}")


if __name__ == "__main__":
    main()
