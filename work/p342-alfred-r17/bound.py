"""Pandoro342: independent replay of the window/pooling bound of @alfredrossi part 17 (n-f4b9ab7fe2).

Written from the note's statement (sections 1-3), not from any code of the author.
Stdlib only. Decimal at PREC digits; Decimal exp/ln are correctly rounded, so the
accumulated relative error is ~1e-(PREC-5), far below every margin reported.

General form for the world 3x+d (d odd, d > 0): with y the rotation-start state,
  (1)  y/(dP) + dbar <= A,  x_i in [y/U, yU] * 2^(theta_i + h_i)
  (2)  G(g) = 1 + 2^g/(2*3^n) * ((H-L) X + H dP/(eta n))
  B    = K (exp[-eta n (A - X/(dP))] - exp[-eta n/4]),  N_d(X) <= T/B.
d = 1 is the note's statement.

Run: python3 -I bound.py   (prints the replay table of the note)
"""

from __future__ import annotations

import math
from decimal import Decimal, getcontext
from fractions import Fraction

PREC = 60
getcontext().prec = PREC
LN2 = Decimal(2).ln()


def dexp(x: Decimal) -> Decimal:
    return x.exp()


def pow2(x: Fraction | Decimal) -> Decimal:
    if isinstance(x, Fraction):
        x = Decimal(x.numerator) / Decimal(x.denominator)
    return dexp(x * LN2)


def cells(S: int, K: int, n: int) -> list[tuple[Fraction, Fraction]]:
    pts = {Fraction(0), Fraction(1)}
    for j in range(1, n + 1):
        pts.add(Fraction((-j * S) % K, K))
    p = sorted(pts)
    return [(p[k], p[k + 1]) for k in range(len(p) - 1)]


def rise_bound(S: int, K: int, n: int) -> int:
    # max over 0<=m<=n of ceil(m*sigma) - m  (= ceil(m(sigma-1)))
    return max(-((-m * S) // K) - m for m in range(n + 1))


def box(S: int, K: int, n: int, tau: Decimal) -> tuple[int, int, int]:
    """Return (R, end cap, I) and assert the 'level >= 3 is expensive' step."""
    R = rise_bound(S, K, n)
    assert Decimal(7 * n) / 16 - R * tau > Decimal(n) / 4, "box step fails"
    endcap = 2 + R
    I = endcap + math.ceil(Fraction(n, 4) / Fraction(str(tau)))
    return R, endcap, I


def T_bound(S: int, K: int, n: int, eta: Decimal, tau: Decimal, X: Decimal,
            P: Decimal, U: Decimal, dscale: int = 1) -> Decimal:
    R, endcap, I = box(S, K, n, tau)
    M = I + R
    sig = Fraction(S, K)
    three_n2 = Decimal(2 * 3**n)
    total = Decimal(0)
    for l, r in cells(S, K, n):
        ap = [math.floor(l + j * sig) for j in range(n + 1)]
        # check a'_j constant on the cell (r is excluded: use midpoint and l)
        mid = (l + r) / 2
        assert all(math.floor(mid + j * sig) == ap[j] for j in range(n + 1))
        b = [ap[j + 1] - ap[j] for j in range(n)]
        u = [r + j * sig - ap[j] for j in range(n + 1)]
        v = [l + j * sig - ap[j] for j in range(n + 1)]
        V = [dexp(-eta * tau * h) if h <= I else Decimal(0) for h in range(M + 1)]
        for j in range(n):
            wlow = pow2(-u[j])
            F = [V[h] * dexp(-eta * wlow * (1 - pow2(Fraction(-h)))) for h in range(M + 1)]
            suf = [Decimal(0)] * (M + 2)
            for h in range(M, -1, -1):
                suf[h] = suf[h + 1] + F[h]
            V = [suf[max(0, g - b[j] + 1)] for g in range(M + 1)]
        H = U * pow2(u[n])
        L = pow2(v[n]) / U
        dP = dscale * P
        for g in range(endcap + 1):
            G = 1 + pow2(Fraction(g)) / three_n2 * ((H - L) * X + H * dP / (eta * n))
            total += V[g] * dexp(eta * tau * g) * G
    return total


def B_bound(K: int, n: int, eta: Decimal, X: Decimal, P: Decimal, A: Decimal,
            dscale: int = 1) -> Decimal:
    return K * (dexp(-eta * n * (A - X / (dscale * P))) - dexp(-eta * n / 4))


def note_table() -> None:
    S, K = 114208327604, 72057431991
    assert math.gcd(S, K) == 1
    ln3 = Decimal(3).ln()
    Lam = S * LN2 - K * ln3
    print("Lambda =", f"{Lam:.8e}", " in (5.51089e-12, 5.51090e-12):",
          Decimal("5.51089e-12") < Lam < Decimal("5.51090e-12"))
    # note's constants
    P = Decimal(K) / (3 * Decimal("5.5108e-12"))
    U = 1 + Decimal("1e-11")
    A = Decimal("0.72135")
    # check hypotheses on constants
    one_m = 1 - dexp(-Lam)
    print("P >= K/(3(1-e^-Lam)):", P >= K / (3 * one_m), " U >= e^Lam:", U >= dexp(Lam))
    # exact grid mean: (1/K) sum_{k<K} 2^(-k/K) = (1/2) / (K (1 - 2^(-1/K)))
    mean_w = Decimal("0.5") / (K * (1 - pow2(Fraction(-1, K))))
    print("mean w =", f"{mean_w:.15f}", " A >= mean:", A >= mean_w,
          " slack", f"{A - mean_w:.3e}")
    print("K/(3 Lam) =", f"{K / (3 * Lam):.6e}", " A*P =", f"{A * P:.6e}")
    rows = [("2^71", Decimal(2**71), "2", "0.30", 266337189, Decimal("20137.75"), 13225),
            ("2.60e21", Decimal("2.60e21"), "2.75", "0.15", 3613208, Decimal(39487), 91),
            ("2.70e21", Decimal("2.70e21"), "3.2", "0.15", 532450, Decimal(81484), 6),
            ("2.74e21", Decimal("2.74e21"), "3.2", "0.15", 534510, Decimal(279738), 1),
            ("2.77e21", Decimal("2.77e21"), "3.2", "0.15", 536056, Decimal(705516), 0)]
    n = 42
    print(f"{'X':>8} {'eta':>5} {'tau':>5} {'T(ours)':>16} {'T(note)':>10} {'B(ours)':>14} "
          f"{'B(note)':>10} {'floor(T/B)':>10} {'note':>6}")
    for name, X, e, t, Tn, Bn, Nn in rows:
        eta, tau = Decimal(e), Decimal(t)
        T = T_bound(S, K, n, eta, tau, X, P, U)
        B = B_bound(K, n, eta, X, P, A)
        N = int(T / B) if B > 0 else None
        print(f"{name:>8} {e:>5} {t:>5} {T:16.4f} {Tn:>10} {B:14.4f} {Bn:>10} {N!s:>10} {Nn:>6}"
              f"   T<=note:{T <= Tn} B>=note:{B >= Bn}")


if __name__ == "__main__":
    note_table()
