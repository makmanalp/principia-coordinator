"""Onset K_0(alpha) of the block-synchronised four-rank inequality (certified enclosures, iv.py).

Row inequality (Theorem A of the note).  W blocks, the R most recent ones coded blind, t = (W-R)/R:
    log_3 G <= log_3(W+1) + c(mu_3) + c(mu_7) + R (M/G) Lbar(t) + t R ((M-G)/G) log_3 18,
with G >= M - 7W - 2L, M = 2S - 3K, Lbar(t) = phi_5 log_3 Z_5(t) + phi_7 log_3 Z_7(t),
mu_r = C(r,2) D_0 / (G 3^k), k = 5R + 2 floor(R phi_7), c(mu) = (1+mu) log_3(1+mu) - mu log_3 mu,
and it needs 3^N >= 2 D_0 for N = 5W + 2 floor(W phi_7).

Assumptions used for the numbers: K >= 10^30 (so sigma - a < 1e-27), 7W + 2L <= 1e-9 M,
D_0 <= (2/3)(ln 2 + 1/K) K^(1+alpha) / C   (from d0_lam and Lambda >= C K^-(1+alpha)).
For x = log_3 K in (x_max(W-1), x_max(W)], x_max(W) = (N(W) - nu)/(1+alpha), window W is used; the
margin is increasing in x there (d/dx of c(mu_3)+c(mu_7) is at most 2 alpha < 1), so it is evaluated
at the left end.  Tail: fixed t = 1/alpha, R = ceil(W/(1+t)), a lower bound that is increasing in W.

`python3 -I onset.py [C]`   prints, per alpha, the first window W_0 from which every window has
positive margin, and log_10 K_0.
"""
from __future__ import annotations

import os
import sys
from decimal import Decimal
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from iv import A, DN, LN2, Iv, log3  # noqa: E402
from margin import log3Z  # noqa: E402

EPS0 = Iv(Fraction(1, 10**9))
TINY = Decimal(10) ** -25
PHI = (8 - 5 * A) / (2 * A - 3)              # phi_7 at sigma = a (upper bound for the true value)
PHI_LOW = PHI.lo - TINY
LOG18 = log3(18)
LOG_2A3 = log3(2 * A - 3)                    # log_3(2a-3) <= log_3(2 sigma - 3)


def floor_mul(w: int, phi_low: Decimal) -> int:
    return int(DN.multiply(Decimal(w), phi_low).to_integral_value(rounding="ROUND_FLOOR"))


def n_dates(w: int) -> int:
    return 5 * w + 2 * floor_mul(w, PHI_LOW)


def cost(mu: Iv) -> Iv:
    m = Iv(mu.hi)
    return ((1 + m) * (1 + m).ln() - m * m.ln()) / Iv(3).ln()


def lbar(t: Fraction) -> Iv:
    z5, z7 = log3Z(5, t), log3Z(7, t)
    assert z7.lo > z5.hi
    return z5 + PHI * (z7 - z5)


class Setup:
    def __init__(self, alpha: Fraction, C: Fraction):
        self.alpha, self.C = alpha, C
        base = Iv(Fraction(2, 3)) * (LN2 + Iv(Fraction(1, 10**30))) / Iv(C)   # D_0 <= base * K^(1+alpha)
        self.nu = log3(2 * base).upper()                                        # 3^N >= 2 D_0
        self.base = base

    def x_max(self, w: int) -> Iv:
        return (Iv(n_dates(w)) - self.nu) / Iv(1 + self.alpha)

    def margin(self, w: int, r: int, x: Iv) -> Iv:
        """Lower end of the returned interval is a certified lower bound of LHS - RHS at log_3 K = x."""
        t = Fraction(w - r, r)
        k = 5 * r + 2 * floor_mul(r, PHI_LOW)
        g_over_k = (2 * A - 3) * (1 - EPS0)       # G/K >= (2a-3)(1-eps0)
        out = x + LOG_2A3 + log3(1 - EPS0) - log3(w + 1)
        for binom in (3, 21):
            mu = Iv(binom) * self.base / g_over_k * (Iv(3).pow(Iv(self.alpha) * x - k))
            out = out - cost(mu)
        out = out - Iv(r) * lbar(t) / (1 - EPS0) - Iv(t * r) * EPS0 / (1 - EPS0) * LOG18
        return out

    def best(self, w: int):
        """Fixed t = 1/alpha first (cached Z); other R only if that fails."""
        x = self.x_max(w - 1)                     # left end of the x-interval served by window w (enclosure)
        num, den = self.alpha.numerator, self.alpha.numerator + self.alpha.denominator
        r0 = -(-w * num // den)                   # ceil(W alpha/(1+alpha)) = ceil(W/(1+t))
        t = 1 / self.alpha
        k = 5 * r0 + 2 * floor_mul(r0, PHI_LOW)
        g_over_k = (2 * A - 3) * (1 - EPS0)
        m = x + LOG_2A3 + log3(1 - EPS0) - log3(w + 1)
        for binom in (3, 21):
            m = m - cost(Iv(binom) * self.base / g_over_k * (Iv(3).pow(Iv(self.alpha) * x - k)))
        m = m - Iv(r0) * lbar(t) / (1 - EPS0) - Iv(t * r0) * EPS0 / (1 - EPS0) * LOG18   # W - R <= t R
        if m.lo > 0:
            return m, r0, x
        bestv, bestr = m, r0
        for r in range(max(1, r0 - 3), min(w, r0 + 3) + 1):
            m = self.margin(w, r, x)
            if m.lo > bestv.lo:
                bestv, bestr = m, r
        return bestv, bestr, x

    def tail(self, w1: int):
        """Lower bound valid for every W >= w1, with t = 1/alpha and R <= (W+t)/(1+t).  Returns
        (value at w1, slope in W); both must be positive."""
        t = 1 / self.alpha
        al = Iv(self.alpha)
        dpb = 5 + 2 * Iv(PHI_LOW)                 # dates per block, lower
        # log_3 mu_r <= log_3 A_r + alpha x_max(W) - k,  k >= R dpb - 2,  R >= W/(1+t)
        # alpha x_max(W) - k <= -alpha nu/(1+alpha) + 2 + 1e-20
        expo = -al * self.nu / (1 + al) + 2 + Iv(Fraction(1, 10**20))
        g_over_k = (2 * A - 3) * (1 - EPS0)
        cq = Iv(0)
        for binom in (3, 21):
            cq = cq + cost(Iv(binom) * self.base / g_over_k * Iv(3).pow(expo))
        lb = lbar(t)
        per_block = lb / (1 - EPS0) / Iv(1 + t) + Iv(t) / Iv(1 + t) * EPS0 / (1 - EPS0) * LOG18
        val = (Iv(w1 - 1) * dpb - 2 - Iv(Fraction(1, 10**20)) - self.nu) / (1 + al) + LOG_2A3 + log3(1 - EPS0) \
            - log3(w1 + 1) - cq - Iv(w1 + t) * per_block
        slope = dpb / (1 + al) - per_block - 1 / (Iv(w1 + 1) * Iv(3).ln())
        return val, slope, cq


def onset(alpha: Fraction, C: Fraction, w1: int, verbose: bool = False):
    st = Setup(alpha, C)
    val, slope, cq = st.tail(w1)
    assert val.lo > 0 and slope.lo > 0, (alpha, w1, val, slope)
    w0 = w1
    rows = []
    for w in range(w1 - 1, 1, -1):
        m, r, x = st.best(w)
        rows.append((w, r, x, m))
        if m.lo > 0:
            w0 = w
        else:
            break
    x0 = st.x_max(w0 - 1)
    log10k0 = x0 * Iv(3).ln() / Iv(10).ln()
    return st, w0, x0, log10k0, rows, (val, slope, cq)


def breakdown(st: Setup, w: int, r: int) -> str:
    x = st.x_max(w - 1)
    t = Fraction(w - r, r)
    k = 5 * r + 2 * floor_mul(r, PHI_LOW)
    g_over_k = (2 * A - 3) * (1 - EPS0)
    cs = [cost(Iv(b) * st.base / g_over_k * Iv(3).pow(Iv(st.alpha) * x - k)) for b in (3, 21)]
    main_term = Iv(r) * lbar(t)
    return (f"W={w} R={r} t={t} N={n_dates(w)} k={k} x={float(x.hi):.3f}: -log_3(2a-3)={-float(LOG_2A3.lo):.3f}, "
            f"log_3(W+1)={float(log3(w + 1).hi):.3f}, c(mu_3)={float(cs[0].hi):.3f}, c(mu_7)={float(cs[1].hi):.3f}, "
            f"R*Lbar={float(main_term.hi):.3f}, x - R*Lbar={float((x - main_term).lo):.3f}")


def main() -> None:
    C = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(1)
    print(f"C = {C}   (statement: K^(1+alpha) Lambda < C for K >= K_0)")
    notes: list[str] = []
    print("alpha     W_0   R   log_3 K_0     log_10 K_0   margin at W_0   first failing window: W, margin   tail check from W_1")
    for al, w1 in (("1/5", 400), ("1/4", 400), ("3/10", 400), ("1/3", 600), ("7/20", 1500), ("9/25", 2500),
                   ("37/100", 6000), ("373/1000", 12000), ("187/500", 20000), ("3/8", 60000)):
        alpha = Fraction(al)
        st, w0, x0, l10, rows, (val, slope, cq) = onset(alpha, C, w1)
        ok = [row for row in rows if row[0] == w0][0]
        bad = [row for row in rows if row[0] == w0 - 1]
        badtxt = f"{bad[0][0]}, {float(bad[0][3].lo):+.3f}" if bad else "none"
        if al in ("3/10", "3/8"):
            notes.append(breakdown(st, w0, ok[1]))
        print(f"{al:9s}{w0:5d} {ok[1]:4d}  {float(x0.hi):10.3f}   {float(l10.hi):10.3f}   {float(ok[3].lo):10.3f}      {badtxt:24s}"
              f"   W_1 = {w1}: value {float(val.lo):.2f}, slope {float(slope.lo):.4f}")

    for n in notes:
        print(n)
    # broken input: at alpha = 19/50 the coefficient exceeds 1 and the tail check must fail
    st = Setup(Fraction(19, 50), C)
    val, slope, _ = st.tail(60000)
    print("broken input alpha = 0.38: tail slope", f"{float(slope.hi):.5f}", "(negative: no onset)" if slope.hi < 0 else "UNEXPECTED")


if __name__ == "__main__":
    main()
