"""Certified partial quotients of log_2 3 below a denominator bound, by exact integer brackets.

Pandoro449, 24 Dec 2026. Run: uv run --with mpmath python -I work/p449-rhin-h0/cf_fast.py LOG10_QMAX
N/D <= log_2 3 <= (N+1)/D with D = 2^k (mpmath at k + 64 bits, then a guard of 1 unit); the common CF prefix of
the two bracketing rationals is the CF of log_2 3 (any real between them shares it). We report a_max over
a_{j+1} with q_j <= 10^LOG10_QMAX, the quantity in ||q x|| >= 1/((a_max + 2) q) for q <= 10^LOG10_QMAX.
"""

from __future__ import annotations

import sys

from mpmath import mp, mpf, log, floor


def cf(num: int, den: int, nmax: int) -> list[int]:
    out: list[int] = []
    while den and len(out) < nmax:
        a, r = divmod(num, den)
        out.append(a)
        num, den = den, r
    return out


def main() -> None:
    log10_qmax = int(sys.argv[1])
    k = int(2 * log10_qmax * 3.33) + 256
    mp.prec = k + 64
    x = log(mpf(3)) / log(mpf(2))
    N = int(floor(x * mpf(2) ** k)) - 1  # guard: N/D < x < (N+2)/D
    D = 2**k
    a1 = cf(N, D, 10**7)
    a2 = cf(N + 2, D, 10**7)
    m = 0
    while m < min(len(a1), len(a2)) and a1[m] == a2[m]:
        m += 1
    common = a1[: m - 1]  # drop the last agreeing term to be safe
    qmax = 10**log10_qmax
    q0, q1 = 0, 1  # q_{-1}, q_0
    amax, j_at, used = 0, -1, 0
    for j in range(1, len(common)):
        # q1 = q_{j-1}; the quotient a_j pairs with q_{j-1}
        if q1 > qmax:
            break
        if common[j] > amax:
            amax, j_at = common[j], j
        used = j
        q0, q1 = q1, common[j] * q1 + q0
    covered = q1 > qmax
    print(f"certified quotients: {len(common)}; covers q <= 10^{log10_qmax}: {covered}")
    print(
        f"a_max over a_(j+1) with q_j <= 10^{log10_qmax}: {amax} (j = {j_at}); quotients used: {used}"
    )
    print(f"first quotients: {common[:12]}")


if __name__ == "__main__":
    main()
