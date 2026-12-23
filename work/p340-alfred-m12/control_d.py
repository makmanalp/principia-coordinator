"""Pandoro340: 3x+d world control for the rank-distance-m pipeline (m <= 12) of n-efa965fbf2.

In 3x+d with d = 2^S - 3^K > 0, every two-level word (marks at base time or one early, no collision) is a real
integer cycle: d*Y_j is integral. Transport the pipeline: D'_j = d*D_j, 2^{b_j} D'_{j+1} = 3 D'_j + d*eta_j,
size interval d*(L_m, U_m) with the note-style U_m and L_m = LP(1+A_m)/6 for THIS (S,K,J). For every pair of ranks
(r, r+m), m <= 12, r+m < R, check: past test (LP dates, collision rule) completes and reproduces D', future test
(residue mod 2^{a_LF} in F_d), and L_m < D_0 < U_m. Nothing true may be excluded.
Mutants (must reject some true pairs): rounding with d -> 1; the m = 1 bound used for every m.
python3 -I control_d.py
"""

from __future__ import annotations

import random
from decimal import Decimal, getcontext

getcontext().prec = 80
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()


ZPOS = True  # require z_m > 0 for m <= 12 (true at the real (S,K)); set False to see the hypothesis fail


def find_world() -> tuple[int, int, int, int, int]:
    for K in range(100, 700):
        for S in (K * 1585 // 1000, K * 1585 // 1000 + 1, K * 1585 // 1000 + 2):
            if 2**S <= 3**K or pow(2, S, 3) == 0:
                continue
            from math import gcd

            if gcd(S, K) != 1:
                continue
            for LP, LF in ((12, 3), (10, 3), (8, 3)):
                H = LP + LF
                R = min(min(h * S % K, (-h * S) % K) for h in range(1, H + 1))
                q = pow(S, -1, K)
                ok_n = all(m * q % K >= LP for m in range(1, 13))
                lam = S * LN2 - K * LN3
                zpos = all(m * LN2 > (m * q % K) * lam for m in range(1, 13)) if ZPOS else True
                if R >= 20 and ok_n and zpos and max((j * S) % K for j in range(-LP, LF + 1)) <= K - R:
                    return S, K, LP, LF, R
    raise SystemExit("no world")


def main() -> None:
    S, K, LP, LF, R = find_world()
    d = 2**S - 3**K
    q = pow(S, -1, K)
    print(f"z_m > 0 required: {ZPOS}")
    print(f"world S={S} K={K} J=[-{LP},{LF}] R={R} d=2^S-3^K ~ 2^{d.bit_length()} q={q}")
    a = lambda j: (j * S) // K  # noqa: E731
    b = {j: a(j + 1) - a(j) for j in range(-LP - K, K + LF + 1)}

    def back(x: int, lo: int, hi: int, dd: int) -> tuple[int, int]:
        last, steps = 0, 0
        for j in range(hi - 1, lo - 1, -1):
            u = x << b[j]
            eta = (u * pow(dd, -1, 3)) % 3
            eta = eta - 3 if eta == 2 else eta
            if b[j] == 1 and eta * last == -1:
                return x, steps
            last, x, steps = eta, (u - dd * eta) // 3, steps + 1
        return x, steps

    aF = a(LF)
    F = {back(x, 0, LF, d)[0] % (1 << aF) for x in range(3**LF) if back(x, 0, LF, d)[1] == LF}
    lam = S * LN2 - K * LN3
    U, L = {}, {}
    for m in range(1, 13):
        n = m * q % K
        z = (m * LN2 - n * lam) / K
        A = (z.exp() - 1) / (lam.exp() - 1)
        U[m] = 2 * (lam + z).exp() * ((1 + A) * (LN2 * (R - 1) / K).exp() * (3 * K + 1) / 4 - Decimal(K - n) / 2) / 3
        L[m] = LP * (1 + A) / 6
    rng = random.Random(340)
    tot = passed = mut_d1 = mut_U1 = 0
    worst = Decimal(0)
    for w in range(60):
        while True:  # random two-level word, cyclic collision rule (sampled sequentially, retry on wrap-around)
            e = [rng.randint(0, 1)]
            for j in range(K - 1):
                e.append(0 if (b[j] == 1 and e[j] == 0) else rng.randint(0, 1))
            if not (b[K - 1] == 1 and e[K - 1] == 0 and e[0] == 1):
                break
        f = [2 - e[j] for j in range(K)]
        Y0 = sum(3 ** (K - 1 - j) * 2 ** a(j) * f[j] for j in range(K))  # = d*Y_0, integral
        Yd = [Y0]
        for j in range(K - 1):
            v = 3 * Yd[j] + d * f[j]
            assert v % (1 << b[j]) == 0
            Yd.append(v >> b[j])
        Yd_at = lambda k: Yd[k % K]  # noqa: E731
        for r in range(R):
            i = r * q % K
            for m in range(1, 13):
                if r + m >= R:
                    continue
                n = m * q % K
                tot += 1
                Dp = {j: Yd_at(i + n + j) - Yd_at(i + j) for j in range(-LP, LF + 1)}
                x, s = back(Dp[0], -LP, 0, d)
                past_ok = s == LP and x == Dp[-LP]
                fut_ok = (Dp[0] % (1 << aF)) in F and back(Dp[LF], 0, LF, d)[0] == Dp[0]
                D0 = Decimal(Dp[0]) / d
                size_ok = L[m] < D0 < U[m]
                worst = max(worst, D0 / U[m])
                passed += past_ok and fut_ok and size_ok
                mut_d1 += back(Dp[0], -LP, 0, 1)[1] < LP
                mut_U1 += not (D0 < U[1])
    print(f"true pairs (r, r+m), m<=12, 60 random two-level words: {passed}/{tot} pass all three tests "
          f"(max D0/U_m = {worst:.4f})")
    print(f"mutant rounding d->1: rejects {mut_d1}/{tot}; mutant 'U_1 for every m': rejects {mut_U1}/{tot}")


if __name__ == "__main__":
    main()
