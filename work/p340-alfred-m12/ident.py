"""Pandoro340: check the rank-distance-m identity of n-efa965fbf2 (generalised) at 60 digits on small rational laps.

For coprime (S,K) with 2^S > 3^K, sigma = S/K, a_j = floor(j sigma), b_j = a_{j+1}-a_j, take ANY positive
(fractional) f_j in (0,2], periodic mod K, and the unique periodic rational solution of 2^{b_j} Y_{j+1} = 3 Y_j + f_j.
Claim: for m >= 1, n = m q mod K (qS - pK = 1), and i with (iS mod K) + m < K (no carry),
  3 (Y_{i+n} - Y_i) = sum_{j<K} 2^{theta_i - theta_{i+j}} e^{j Lam/K} f_{i+j} (A_m + e^{z_m} 1[j<n]),
  Lam = S ln2 - K ln3, z_m = (m ln2 - n Lam)/K, A_m = (e^{z_m}-1)/(e^Lam - 1).
Also checks the note-style upper bound and the lower-bound ingredient. Negative controls: carry case, and m -> m+1 in z.
python3 -I ident.py
"""

from __future__ import annotations

import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 60
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()


def lap(S: int, K: int, f: list[Fr]) -> list[Fr]:
    a = [(j * S) // K for j in range(K + 1)]
    y0 = sum(Fr(3 ** (K - 1 - j) * 2 ** a[j]) * f[j] for j in range(K)) / (2**S - 3**K)
    Y = [y0]
    for j in range(K):
        Y.append((3 * Y[j] + f[j]) / 2 ** (a[j + 1] - a[j]))
    assert Y[K] == Y[0]
    return Y[:K]


def dec(x: Fr) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def rhs(S: int, K: int, f: list[Fr], i: int, m: int, n: int, mz: int) -> Decimal:
    lam = S * LN2 - K * LN3
    z = (mz * LN2 - n * lam) / K
    A = (z.exp() - 1) / (lam.exp() - 1)
    ez = z.exp()
    th = lambda k: Decimal(k * S % K) / K  # noqa: E731
    ti = th(i)
    tot = Decimal(0)
    for j in range(K):
        w = (LN2 * (ti - th(i + j))).exp() * (lam * j / K).exp()
        tot += w * dec(f[(i + j) % K]) * (A + (ez if j < n else 0))
    return tot


def ubound(S: int, K: int, i: int, m: int, n: int) -> Decimal:
    lam = S * LN2 - K * LN3
    z = (m * LN2 - n * lam) / K
    A = (z.exp() - 1) / (lam.exp() - 1)
    ti = Decimal(i * S % K) / K
    return 2 * (lam + z).exp() * ((1 + A) * (LN2 * ti).exp() * (3 * K + 1) / 4 - Decimal(K - n) / 2) / 3


def main() -> None:
    rng = random.Random(340)
    pairs = [(8, 5), (13, 8), (27, 17), (35, 22), (46, 29), (65, 41), (149, 94)]
    tot_ok = tot = carry_bad = carry_tot = wrongm_bad = ub_ok = lb_ok = 0
    worst = Decimal(0)
    for S, K in pairs:
        assert 2**S > 3**K
        q = pow(S, -1, K)
        for trial in range(4):
            if trial == 0:
                f = [Fr(2)] * K  # extreme for the upper bound
            elif trial == 1:
                f = [Fr(rng.randint(1, 2)) for _ in range(K)]  # two-level
            else:
                f = [Fr(rng.randint(1, 2000), 1000) for _ in range(K)]  # fractional in (0,2]
            Y = lap(S, K, f)
            for m in range(1, min(12, K - 1) + 1):
                n = m * q % K
                for i in range(K):
                    D0 = Y[(i + n) % K] - Y[i]
                    r = rhs(S, K, f, i, m, n, m)
                    rel = abs(3 * dec(D0) - r) / r
                    if (i * S % K) + m < K:
                        tot += 1
                        worst = max(worst, rel)
                        tot_ok += rel < Decimal(10) ** -50
                        ub_ok += dec(D0) < ubound(S, K, i, m, n)
                        # lower-bound ingredient: D0 >= (1/3) * sum over j in [n-L, n) of W f (A+e^z), W > 1/2
                        lb_ok += D0 > 0
                        wrong = rhs(S, K, f, i, m, n, m + 1)
                        wrongm_bad += abs(3 * dec(D0) - wrong) / r > Decimal(10) ** -6
                    else:
                        carry_tot += 1
                        carry_bad += rel > Decimal(10) ** -6
    print(f"no-carry cases: {tot_ok}/{tot} identity holds to 1e-50 (worst rel {worst:.2e})")
    print(f"note-style upper bound D0 < U(theta_i): {ub_ok}/{tot};  D0 > 0: {lb_ok}/{tot}")
    print(f"negative control, z with m+1: identity broken in {wrongm_bad}/{tot}")
    print(f"negative control, carry cases (theta_i + m/K >= 1): identity broken in {carry_bad}/{carry_tot}")


if __name__ == "__main__":
    main()
