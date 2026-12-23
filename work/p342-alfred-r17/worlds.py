"""Pandoro342: the part-17 bound in the unit worlds 3x+D, D = 2^S - 3^K (row 40 style).

In 3x+D the balanced word h = 0 is an integer cycle. Its minimum, in units of D*P,
sits near A ~ 0.72, above the scaled 'none' threshold 2.77e21/P ~ 0.6355 of the
3x+1 table. So the scaled argument must NOT give N_D(min) = 0 there: the bound must
be >= 1 at X = that minimum. Checked for (65,41), W+ (485,306) and the main shape
(where D is only known through Decimal: 3^K (e^Lam - 1)).

Run: python3 -I worlds.py
"""

from __future__ import annotations

import math
import os
import sys
from decimal import Decimal, getcontext

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bound  # noqa: E402

getcontext().prec = 60
import decimal  # noqa: E402

getcontext().Emax = decimal.MAX_EMAX


def balanced_min(S: int, K: int) -> tuple[int, int]:
    D = 2**S - 3**K
    a = [(i * S) // K for i in range(K + 1)]
    y = sum(3 ** (K - 1 - j) * 2 ** a[j] for j in range(K))
    x, m = y, y
    for j in range(K - 1):
        num = 3 * x + D
        g = a[j + 1] - a[j]
        assert num % (1 << g) == 0
        x = num >> g
        m = min(m, x)
    assert 3 * x + D == y << (S - a[K - 1])
    return D, m


def consts(S: int, K: int) -> tuple[Decimal, Decimal, Decimal, Decimal]:
    Lam = S * bound.LN2 - K * Decimal(3).ln()
    P = K / (3 * (1 - (-Lam).exp())) * (1 + Decimal("1e-30"))
    U = Lam.exp() * (1 + Decimal("1e-30"))
    A = Decimal("0.5") / (K * (1 - bound.pow2(bound.Fraction(-1, K)))) * (1 + Decimal("1e-30"))
    return Lam, P, U, A


def best(S: int, K: int, d: Decimal, X: Decimal, P: Decimal, U: Decimal, A: Decimal,
         ns: list[int]) -> tuple[Decimal, tuple]:
    out = (Decimal("Infinity"), ())
    for n in ns:
        for e in ("1", "2", "3.2", "5"):
            for t in ("0.15", "0.3"):
                eta, tau = Decimal(e), Decimal(t)
                try:
                    bound.box(S, K, n, tau)
                except AssertionError:
                    continue
                B = K * ((-eta * n * (A - X / (d * P))).exp() - (-eta * n / 4).exp())
                if B <= 0:
                    continue
                T = bound.T_bound(S, K, n, eta, tau, X, P, U, 1) if d == 1 else None
                if T is None:
                    # dscale must be an int in T_bound; pass P*d via P and dscale 1
                    T = bound.T_bound(S, K, n, eta, tau, X, d * P, U, 1)
                r = T / B
                if r < out[0]:
                    out = (r, (n, e, t))
    return out


def main() -> None:
    for S, K, ns in ((65, 41, [8, 14, 20]), (485, 306, [20, 42])):
        D, m = balanced_min(S, K)
        Lam, P, U, A = consts(S, K)
        d = Decimal(D)
        frac = Decimal(m) / (d * P)
        r, par = best(S, K, d, Decimal(m), P, U, A, ns)
        print(f"({S},{K}) D~2^{math.log2(D):.2f} balanced-cycle min ~2^{math.log2(m):.2f} "
              f"min/(DP)={frac:.6f} min/D={m / D:.1f}  best bound N_D(min) <= {r:.4g} at "
              f"(n,eta,tau)={par}  -> {'consistent (>=1)' if r >= 1 else 'VIOLATION'}")
    # main shape, unit world: D = 3^K (e^Lam - 1), balanced minimum ~ A*D*P (h = 0)
    S, K = 114208327604, 72057431991
    Lam, P, U, A = consts(S, K)
    d = (K * Decimal(3).ln()).exp() * (Lam.exp() - 1)
    X = Decimal("0.70") * d * P  # below the balanced cycle (h=0 gives y/(dP) >= e^-Lam*mean ~ 0.7213)
    B = K * ((-Decimal(3.2) * 42 * (A - X / (d * P))).exp() - (-Decimal(3.2) * 42 / 4).exp())
    T = bound.T_bound(S, K, 42, Decimal("3.2"), Decimal("0.15"), X, d * P, U, 1)
    print(f"main shape, 3x+D (D~10^{(d.log10()):.6e}): at X=0.70 DP the note's parameters give "
          f"N_D <= 10^{(T / B).log10():.6e}  (the 3x+1 table's scaled cut 2.77e21/P = "
          f"{Decimal('2.77e21') / P:.4f})")


if __name__ == "__main__":
    main()
