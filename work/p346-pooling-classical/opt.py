"""Grid-optimise the per-shape log count over (eta, tau, gam) for given (S,K), n."""
from __future__ import annotations

import math
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
from pershape import log_count  # noqa: E402

X = 2.0**71


def best(S: int, K: int, n: int, xi: float) -> tuple[float, tuple[float, float, float]]:
    bestv, arg = math.inf, (0.0, 0.0, 0.0)
    for gf in (0.2, 0.35, 0.5, 0.65, 0.8, 0.9):
        gam = gf * xi
        for tf in (0.2, 0.4, 0.6, 0.8):
            tau = tf * gam / 0.586
            if 26 + n / tau > 6000:
                continue
            for eta in (0.5, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128):
                try:
                    v = log_count(S, K, X, eta, tau, gam, n)
                except (OverflowError, ValueError, ZeroDivisionError):
                    continue
                if v < bestv:
                    bestv, arg = v, (eta, tau, gam)
    return bestv, arg


if __name__ == "__main__":
    from decimal import Decimal
    pairs = [(114208327604, 72057431991), (217976794617, 137528045312), (1411629234715, 890638885193),
             (8573543875303, 5409303924479), (18340740190704, 11571718688839)]
    ns = [int(a) for a in sys.argv[1:]] or [42]
    for S, K in pairs:
        lam = S * Decimal(2).ln() - K * Decimal(3).ln()
        xi = float(3 * Decimal(2) ** 71 * lam / K)
        for n in ns:
            v, arg = best(S, K, n, xi)
            print(f"S={S} K={K} xi={xi:.4g} n={n}: min log10 count = {v/math.log(10):.3f} at eta,tau,gam={arg}", flush=True)
