"""Dingus201: numbers behind docs/dossiers/two-level.md (stdlib; python3 -I compose.py).

1. Lean onsets of SwitchDensityAllK.onset and TwoLevelSparseAllK with Rhin's constants.
2. Spacing (hsp) from the certified continued fraction table alone: up to which K.
3. Minority-fraction floor nu0(mu) (alfredrossi n-ac05f91f36 (3)) and switch floor tau0(mu)
   (Dingus189 n-f9823718e5 Cor D) as functions of the true exponent mu, Lambda = K^-mu.
4. Finite minority floors for K > 10^10499 with Rhin / with the quoted one-sided bound.
Floats unless marked exact. Nothing here is Lean-checked.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(0)
RHO = math.log2(3)
LOG10 = math.log(10)


def lg(x: float) -> float:
    return math.log10(x)


# ---------------------------------------------------------------- 1. Lean onsets
def switch_onset_log10(log10_c: float, mu: float) -> tuple[int, int, float]:
    """log10 of SwitchDensityAllK.onset c mu (c <= 1), with M and tauDen."""
    m = math.ceil(mu) + 1
    lc = min(log10_c, 0.0) + lg(math.log(2))  # log10 C'
    t1 = lg(5832) + 4 * m * lg(48 * m) - 3 * lc
    t2 = lg(189) + 2 * m * (m + 2) * lg(4 * m * (m + 2)) - (2 * m + 1) * lc
    return m, 32 * m * m, max(t1, t2)


def sparse_onset_log10(log10_c: float, mu: float) -> float:
    m = math.ceil(mu)
    log_b = m * lg(m + 8) + lg(m + 10) + (m + 2) * lg(2 * m + 4)
    return max(2 * lg(16 * mu + 96), lg(2) - log10_c, 2 * (lg(2) + log_b - log10_c))


def part1() -> None:
    print("== 1. Lean onsets with Rhin as hIM")
    # Rhin: |q ln3 - p ln2| >= max(|p|,q)^-13.3; for |p| <= 3q: |q beta - p| >= (3q)^-13.3 / ln 2
    c_rhin = -13.3 * lg(3) - lg(math.log(2))
    for name, lc, mu in (
        ("Rhin c=3^-13.3/ln2, mu=13.3", c_rhin, 13.3),
        ("integer form c=3^-14, mu=14", -14 * lg(3), 14.0),
    ):
        m, den, on = switch_onset_log10(lc, mu)
        print(
            f"  {name}: log10 c = {lc:.3f}; switch: M={m}, tauDen={den}, log10 onset = {on:.1f};"
            f" sparse: log10 K0 = {sparse_onset_log10(lc, mu):.1f},"
            f" N <= K/({4 * (mu + 5) ** 2:.1f} ln^2 K)"
        )
    # (3q)^-13.3/ln2 >= 3^-14 q^-14 for q >= 1: exact check of the constant at q = 1
    assert 3**-13.3 / math.log(2) > 3**-14


# ---------------------------------------------------------------- 2. hsp from the table
def part2() -> None:
    print("== 2. hsp from the certified table alone (exact integers for q_n)")
    cf = [
        int(t)
        for t in Path(__file__)
        .with_name("..")
        .resolve()
        .joinpath("d190-convergent", "cf_log2_3.txt")
        .read_text()
        .split()
    ]
    n_terms = len(cf)
    amax = max(cf[1:])
    p0, q0, p1, q1 = 1, 0, cf[0], 1
    for a in cf[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
    digits = len(str(q1))
    print(
        f"  terms {n_terms}, max partial quotient {amax} at index {cf.index(amax)},"
        f" last q has {digits} digits"
    )
    # For l < q_N (all quotients up to a_N certified): ||l beta|| >= ||q_n beta|| > 1/(q_n+q_{n+1})
    # >= 1/((amax+2) l).  hsp_of_spacing needs 2 ln2 + L(2+ln K)/3 < K ln2 * delta, delta = 1/((amax+2) L).
    # With L <= 2.4 log_3 K + 4 (d = ceil(K^(2/5)), n-bc4f34192c) check at K = 10^10499 and that
    # the ratio only improves; the binding condition is L < q_{N-1}.
    for d10 in (10499, 10**6, 10**100):
        ln_k = d10 * LOG10
        big_l = 2.4 * ln_k / math.log(3) + 4
        lhs = lg(2 * math.log(2) + big_l * (2 + ln_k) / 3)
        rhs = d10 + lg(math.log(2)) - lg((amax + 2) * big_l)
        print(
            f"  K = 10^{d10:.3g}: L ~ {big_l:.3g}; log10 lhs = {lhs:.1f} < log10 rhs = {rhs:.4g}"
        )
    # largest K with L < q_{N-1}: log_3 K < (q_{N-1} - 4)/2.4
    dq = len(str(q0)) - 1  # q_{N-1} >= 10^dq
    print(
        f"  q_(N-1) >= 10^{dq}; L < q_(N-1) holds for log10 K < 10^{dq} * {math.log10(3) / 2.4:.4f}"
        f" = 10^{dq + lg(math.log10(3) / 2.4):.2f}"
    )
    # same with the quoted external certificate (q <= 2.5 * 2^327680, quotients <= 698813)
    dq2 = 327680 * lg(2) + lg(2.5)
    print(
        f"  quoted external table: q <= 10^{dq2:.1f}; log10 K < 10^{dq2 + lg(math.log10(3) / 2.4):.1f}"
    )


# ---------------------------------------------------------------- 3. floors as functions of mu
def r_of(z: float) -> float:
    return math.log2((1 + z) ** 2 / (1 + z + z * z))


def f_of(z: float, t: float) -> float:
    return math.log2(1 + z) - 0.414 * r_of(z) - t * math.log2(z)


def min_f(t: float) -> tuple[float, float]:
    """min over 0<z<1 of F(z,t) by golden section on log z (F is unimodal in z)."""
    lo, hi = math.log(1e-9), 0.0
    g = (math.sqrt(5) - 1) / 2
    for _ in range(200):
        a, b = hi - g * (hi - lo), lo + g * (hi - lo)
        if f_of(math.exp(a), t) < f_of(math.exp(b), t):
            hi = b
        else:
            lo = a
    z = math.exp((lo + hi) / 2)
    return f_of(z, t), z


def nu0(target: float) -> float:
    """largest t <= 1/2 with min_z F(z,t) < target (minority fraction must exceed it)."""
    if min_f(0.5)[0] < target:
        return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(80):
        mid = (lo + hi) / 2
        if min_f(mid)[0] < target:
            lo = mid
        else:
            hi = mid
    return lo


def h2(x: float) -> float:
    return 0.0 if x in (0.0, 1.0) else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def tau0(mu: float) -> float:
    """Cor D: excluded if switches/K < tau0, mu * g(tau0) = log2 3, g = h2 + id on [0, 2/3]."""
    target = RHO / mu
    if h2(2 / 3) + 2 / 3 <= target:
        return 2 / 3
    lo, hi = 0.0, 2 / 3
    for _ in range(80):
        mid = (lo + hi) / 2
        if h2(mid) + mid < target:
            lo = mid
        else:
            hi = mid
    return lo


def part3() -> None:
    print(
        "== 3. limiting floors by true exponent mu (Lambda = K^-mu); nu0: minority/K, tau0: switches/K"
    )
    # reproduce the five table rows of n-ac05f91f36 as a control
    for z, t, bound in (
        (0.019, 0.011, 0.0791),
        (0.029, 0.0168, 0.1105),
        (0.054, 0.033, 0.1852),
        (0.097, 0.058, 0.2786),
        (0.255, 0.155, 0.5278),
    ):
        assert f_of(z, t) < bound, (z, t)
    print("  control: the five F(z,t) rows of n-ac05f91f36 hold")
    for mu in (1.4, 1.4496, 1.5, 2.0, 3.0, 25 / 6, 14 / 3, 5.2, 8.0, 13.3):
        print(
            f"  mu = {mu:7.4f}: nu0 = {nu0(RHO / (1 + mu)):.4f}   tau0 = {tau0(mu):.4f}"
            f"   (tau0/2 = {tau0(mu) / 2:.4f})"
        )


# ---------------------------------------------------------------- 4. finite floors past the table
def part4(top: int) -> None:
    print(f"== 4. finite minority floors for K > 10^{top}")
    x = top * math.log2(10)

    def floor_for(log2_4z_coeff: float, log2_4z_const: float) -> tuple[float, float]:
        # l <= log_3(4Z) + 1; need X > log2(l+1) + l F + 1.5 R; worst case at the left end X
        best = (0.0, 0.0)
        for i in range(1, 4000):
            z = i / 4000
            ell = (log2_4z_coeff * x + log2_4z_const) / RHO + 1
            # largest t with log2(l+1) + l F(z,t) + 1.5 R(z) < X
            room = (
                x
                - math.log2(ell + 1)
                - 1.5 * r_of(z)
                - ell * (math.log2(1 + z) - 0.414 * r_of(z))
            )
            t = room / (ell * -math.log2(z))
            if t > best[0]:
                best = (t, z)
        return best

    # Rhin as quoted there: 4Z < 700 K^14.3
    t, z = floor_for(14.3, math.log2(700))
    print(
        f"  Rhin at (K,S):   minority/K > {t:.4f} (z = {z:.3f}); l/X = {(14.3 + math.log2(700) / x) / RHO:.3f}"
    )
    # one-sided bound as quoted: Lambda > 2^-18433 K^-14/3, 4Z = 4K/(3 Lambda) < (4/3) 2^18433 K^(17/3)
    t, z = floor_for(17 / 3, 18433 + math.log2(4 / 3))
    print(
        f"  quoted 14/3:     minority/K > {t:.4f} (z = {z:.3f});"
        f" l/X = {(17 / 3 + 18434 / x) / RHO:.3f}; effective exponent {14 / 3 + 18433 / x:.3f}"
    )
    # the same floors are monotone in X: check at a larger X that they only grow
    # (l/X decreases, log2(l+1)/X decreases)


def part5(top: int) -> None:
    print(
        f"== 5. finite switch floor for K > 10^{top} from Proposition D of n-f9823718e5"
    )
    # log2(J/((2L+1)(n+1))) <= n g(T/J), 3^n > 2 D_0, D_0 <= (2/3)(ln2+1/K)/Lambda,
    # L least with 8(2dK^2+3) < 3^L, d = ceil(1/(K Lambda)).  Lambda >= lam(K) one-sided at (K,S).
    log3k = top * math.log(10) / math.log(3)
    x = top * math.log2(10)
    for name, e, const3 in (
        ("Rhin S^-13.3, S < 1.586 K", 13.3, 13.3 * math.log(1.586, 3)),
        ("quoted 2^-18433 K^-14/3", 14 / 3, 18433 * math.log(2, 3)),
    ):
        n = e * log3k + const3 + math.log(2 * 0.6932 * 2 / 3, 3) + 1  # 3^n > 2 D_0
        big_l = (e + 1) * log3k + const3 + math.log(16.1, 3) + 1 + 1
        need = (x - math.log2((2 * big_l + 1) * (n + 1)) - 1e-6) / n  # g(T/J) >= need
        lo, hi = 0.0, 2 / 3
        for _ in range(80):
            mid = (lo + hi) / 2
            if h2(mid) + mid < need:
                lo = mid
            else:
                hi = mid
        print(
            f"  {name}: n <= {n:.0f}, L <= {big_l:.0f}, g(T/J) >= {need:.5f}, T/J > {lo:.4f}"
        )
    # minimum of the cycle: Lambda < K^-7/5 gives x_max > (K/Lambda - 1)/3 and x_min > x_max/(4 e^Lambda)
    print(
        f"  min x > K^(12/5)/{12 * math.exp(1e-10) + 0.1:.1f}; at K = 10^{top}: > 10^{top * 2.4 - lg(12.1):.0f}"
    )


def main() -> None:
    part1()
    part2()
    part3()
    for top in (10499, 100000):
        part4(top)
        part5(top)
    # exact: 3^-13.3 > 3^-14 trivially; ceil(13.3)+1 = 15; 32*15^2 = 7200
    assert Fraction(32 * 15 * 15) == 7200


if __name__ == "__main__":
    main()
