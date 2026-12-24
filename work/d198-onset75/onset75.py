"""Onset K_0 of the overlapping four-rank count at block ends (Theorem A' of the note), alpha = 2/5.
Certified enclosures with Dingus197's interval arithmetic (work/d197-fourrank/iv.py; credit).

Row inequality (A'), uniform exponent t, W - R <= t (R - 1):
    log_3 G <= log_3(W+2) + c(mu_3) + c(mu_7)
               + (1/G) [M_5 log n_5 + M_7 log n_7 + (R-1) ((M - 2 rho) w_55 + rho (w_57 + w_75))]
               + ((M-G)/G) [t (R-1) gmax + (t/2) log_3 18],
G = M - 7(W+1) - 2L, w_AB >= log_3 ||W_AB||_F, n_l = number of listed words, mu_r >= C(r,2) D_0/(G 3^k),
k = 5R + 2 floor(R rho/M), and 3^N >= 2 D_0 for N = 5W + 2 floor(W rho/M).
Mixed form (A''): n_p recent pairs at exponent p/2 with sum_p n_p = R-1 and sum_p (p/2) n_p >= W - R.

Assumptions for the numbers (as in d197/onset.py): K >= 10^30, so 0 < sigma - a < 1e-27 and
rho/M in [phi - 1e-25, phi); 7(W+1) + 2L <= 1e-9 M;  D_0 <= (2/3)(ln 2 + 1/K) K^(1+alpha)/C.
For x = log_3 K in (x_max(W-1), x_max(W)], x_max(W) = (N(W) - nu)/(1+alpha), window W is used; the
margin increases in x there, so it is evaluated at the left end.  Tail: uniform t = 5/2,
R = ceil((W+t)/(1+t)), a lower bound that is increasing in W.

usage: python3 -I onset75.py CERT.json [C] [--mixed] [--w1 N]
"""
from __future__ import annotations

import json
import os
import sys
from decimal import Decimal
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "d197-fourrank"))
from iv import A, DN, LN2, Iv, log3  # noqa: E402

ALPHA = Fraction(2, 5)
EPS0 = Iv(Fraction(1, 10**9))
TINY = Decimal(10) ** -25
PHI = (8 - 5 * A) / (2 * A - 3)
PHI_LOW = PHI.lo - TINY
LOG18 = log3(18)
LOG_2A3 = log3(2 * A - 3)
LN3 = Iv(3).ln()
PIECES = 6


def floor_mul(w: int, phi_low: Decimal) -> int:
    return int(DN.multiply(Decimal(w), phi_low).to_integral_value(rounding="ROUND_FLOOR"))


def n_dates(w: int) -> int:
    return 5 * w + 2 * floor_mul(w, PHI_LOW)


def cost(mu: Iv) -> Iv:
    m = Iv(mu.hi)
    return ((1 + m) * (1 + m).ln() - m * m.ln()) / LN3


class Cert:
    """Per exponent p (t = p/2): lambda_p = (1-2phi) w_55 + phi (w_57 + w_75) trits per pair (upper),
    and gmax_p >= max over listed pairs of -log_3 p(u,v)."""

    def __init__(self, path: str):
        d = json.load(open(path))
        self.n = {l: int(d["nwords"][str(l)]) for l in (5, 7)}
        assert self.n == {5: 93615, 7: 7395585}
        self.e_end = (1 - PHI) * log3(self.n[5]) + PHI * log3(self.n[7])
        self.w: dict[int, dict[str, Iv]] = {}
        self.lam: dict[int, Iv] = {}
        self.gmax: dict[int, Iv] = {}
        for key, rec in d.items():
            if not key.isdigit():
                continue
            p = int(key)
            w = {}
            for pair in ("55", "57", "75"):
                w[pair] = (log3(int(rec["N" + pair])) - rec["scale_exp"] * log3(10)) / 2
            assert w["57"].lo + w["75"].lo > 2 * w["55"].hi and w["55"].lo > 0
            self.w[p] = w
            self.lam[p] = Iv(((1 - 2 * PHI) * w["55"] + PHI * (w["57"] + w["75"])).hi)
            mf = int(d["maxfiber"]["7"])
            assert mf == 18
            self.gmax[p] = max((log3(Fraction(mf * rec[f"L{a}"]["max"], rec[f"L{a}"]["min"])) for a in (5, 7)),
                               key=lambda v: v.hi)


class Setup:
    def __init__(self, cert: Cert, C: Fraction, mixed: bool):
        self.cert, self.C, self.mixed = cert, C, mixed
        self.base = Iv(Fraction(2, 3)) * (LN2 + Iv(Fraction(1, 10**30))) / Iv(C)   # D_0 <= base K^(1+alpha)
        self.nu = log3(2 * self.base).upper()
        self.g_over_k = (2 * A - 3) * (1 - EPS0)

    def x_max(self, w: int) -> Iv:
        return (Iv(n_dates(w)) - self.nu) / Iv(1 + ALPHA)

    def quot(self, x: Iv, k: int) -> Iv:
        out = Iv(0)
        for binom in (3, 21):
            out = out + cost(Iv(binom) * self.base / self.g_over_k * Iv(3).pow(Iv(ALPHA) * x - k))
        return out

    def plan(self, w: int, r: int) -> dict[int, int] | None:
        """Numbers n_p of recent pairs at exponent p/2: sum = r-1, coverage sum (p/2) n_p >= w - r."""
        need2, pairs = 2 * (w - r), r - 1          # need sum p n_p >= need2
        if pairs < 1:
            return None
        ps = sorted(self.cert.lam) if self.mixed else [5]
        if 5 * pairs >= need2:
            lo = [p for p in ps if p < 5]
            if lo and lo[-1] == 4:
                n5 = max(0, need2 - 4 * pairs)
                return {4: pairs - n5, 5: n5} if n5 <= pairs else None
            return {5: pairs}
        if 6 in ps and 6 * pairs >= need2:
            n6 = need2 - 5 * pairs
            return {5: pairs - n6, 6: n6}
        return None

    def margin(self, w: int, r: int, x: Iv) -> Iv | None:
        pl = self.plan(w, r)
        if pl is None:
            return None
        k = 5 * r + 2 * floor_mul(r, PHI_LOW)
        main = sum((Iv(n) * self.cert.lam[p] for p, n in pl.items()), Iv(0))
        err = sum((Iv(Fraction(p, 2) * n) * self.cert.gmax[p] for p, n in pl.items()), Iv(0)) + 3 * LOG18
        return (x + LOG_2A3 + log3(1 - EPS0) - log3(w + 2) - self.quot(x, k)
                - (self.cert.e_end + main) / (1 - EPS0) - EPS0 / (1 - EPS0) * err)

    def best(self, w: int):
        """Window w serves x in (x_max(w-1), x_max(w)].  The interval is cut into PIECES equal pieces; on each
        piece the best admissible (R, plan) is taken and the margin, increasing in x, is evaluated at the
        piece's left end.  Returns the least of these margins, the R of the first piece, and x_max(w-1)."""
        x_lo, x_hi = self.x_max(w - 1), self.x_max(w)
        r0 = -(-(2 * w + 5) // 7)                  # least R with W - R <= (5/2)(R - 1)
        cands = range(max(2, r0 - 5), r0 + 2) if self.mixed else (r0,)
        pieces = PIECES if self.mixed else 1
        worst, r_first = None, r0
        for i in range(pieces):
            x = Iv((x_lo + (x_hi - x_lo) * Iv(Fraction(i, pieces))).lo) if i else x_lo
            bestv, bestr = None, r0
            for r in cands:
                m = self.margin(w, r, x)
                if m is not None and (bestv is None or m.lo > bestv.lo):
                    bestv, bestr = m, r
            assert bestv is not None
            if i == 0:
                r_first = bestr
            if worst is None or bestv.lo < worst.lo:
                worst = bestv
        return worst, r_first, x_lo

    def tail(self, w1: int):
        """Lower bound for every W >= w1 with uniform t = 5/2, R = ceil((W+t)/(1+t)):
        (W+t)/(1+t) <= R <= (W+t)/(1+t) + 1, so R - 1 <= (W+t)/(1+t).  Returns (value at w1, slope)."""
        t = Fraction(5, 2)
        al = Iv(ALPHA)
        dpb = 5 + 2 * Iv(PHI_LOW)
        # alpha x_max(W) - k <= alpha (W dpb - nu)/(1+alpha) - R dpb + 2 <= -alpha nu/(1+alpha) + 2 - t dpb/(1+t)
        expo = -al * self.nu / (1 + al) + 2 - Iv(t / (1 + t)) * dpb + Iv(Fraction(1, 10**20))
        cq = Iv(0)
        for binom in (3, 21):
            cq = cq + cost(Iv(binom) * self.base / self.g_over_k * Iv(3).pow(expo))
        per_block = (self.cert.lam[5] / (1 - EPS0) + Iv(t) * EPS0 / (1 - EPS0) * self.cert.gmax[5]) / Iv(1 + t)
        val = ((Iv(w1 - 1) * dpb - 2 - self.nu) / (1 + al) + LOG_2A3 + log3(1 - EPS0) - log3(w1 + 2) - cq
               - self.cert.e_end / (1 - EPS0) - EPS0 / (1 - EPS0) * 3 * LOG18 - Iv(w1 + t) * per_block)
        slope = dpb / (1 + al) - per_block - 1 / (Iv(w1 + 2) * LN3)
        return val, slope, cq


def breakdown(st: Setup, w: int, r: int) -> str:
    x = st.x_max(w - 1)
    k = 5 * r + 2 * floor_mul(r, PHI_LOW)
    pl = st.plan(w, r)
    assert pl is not None
    main = sum((Iv(n) * st.cert.lam[p] for p, n in pl.items()), Iv(0))
    return (f"W={w} R={r} pairs={pl} N={n_dates(w)} k={k} x={float(x.hi):.3f}: -log_3(2a-3)={-float(LOG_2A3.lo):.4f}, "
            f"log_3(W+2)={float(log3(w + 2).hi):.3f}, quotients={float(st.quot(x, k).hi):.3f}, "
            f"ends={float(st.cert.e_end.hi):.3f}, pairs total={float(main.hi):.3f}, x - pairs={float((x - main).lo):.3f}, "
            f"margin={float(st.margin(w, r, x).lo):.3f}")


def main() -> None:
    a = sys.argv[1:]
    cert = Cert(a[0])
    C = Fraction(a[1]) if len(a) > 1 and not a[1].startswith("--") else Fraction(1)
    mixed = "--mixed" in a
    w1 = int(a[a.index("--w1") + 1]) if "--w1" in a else 12000
    al = Iv(ALPHA)
    print(f"alpha = 2/5, C = {C}, mixed exponents = {mixed}")
    for p in sorted(cert.w):
        w = cert.w[p]
        coef = al * cert.lam[p] / (5 + 2 * PHI)
        print(f"p={p} (t={p}/2): w_55 <= {float(w['55'].hi):.6f}, w_57 <= {float(w['57'].hi):.6f}, w_75 <= {float(w['75'].hi):.6f}, "
              f"lambda <= {float(cert.lam[p].hi):.6f} per pair, gmax <= {float(cert.gmax[p].hi):.3f}"
              + (f", coefficient kappa in [{float(coef.lo):.9f}, {float(coef.hi):.9f}], margin >= {float((1 - coef).lo):.9f}" if p == 5 else ""))
    print(f"ends: (1-phi) log_3 n_5 + phi log_3 n_7 <= {float(cert.e_end.hi):.6f}; phi = {float(PHI.hi):.9f}; "
          f"dates per block = {float((5 + 2 * PHI).hi):.6f}")
    st = Setup(cert, C, mixed)
    val, slope, cq = st.tail(w1)
    print(f"tail from W_1 = {w1}: value {float(val.lo):.3f}, slope {float(slope.lo):.5f} per block, quotient bound {float(cq.hi):.3f}")
    assert val.lo > 0 and slope.lo > 0
    w0 = w1
    first_pass = None
    fails = []
    for w in range(w1 - 1, 8, -1):
        m, r, x = st.best(w)
        if m.lo > 0:
            if not fails:
                w0 = w
            first_pass = (w, r, x, m)
        else:
            fails.append((w, r, m))
            if len(fails) > 4000:
                break
    x0 = st.x_max(w0 - 1)
    l10 = x0 * LN3 / Iv(10).ln()
    m0, r0, _ = st.best(w0)
    print(f"onset: every window W >= W_0 = {w0} has positive margin; R = {r0}; log_3 K_0 = {float(x0.hi):.3f}; "
          f"log_10 K_0 = {float(l10.hi):.3f}; margin at W_0 = {float(m0.lo):.4f}")
    if fails:
        w, r, m = fails[0]
        print(f"last failing window: W = {w}, R = {r}, margin {float(m.hi):+.4f}")
    if first_pass:
        w, r, x, m = first_pass
        print(f"(first window that passes at all in the scan: W = {w}, log_10 K = {float((x * LN3 / Iv(10).ln()).hi):.2f})")
    print(breakdown(st, w0, r0))
    # the top of the convergent table
    xt = Iv(10499) * Iv(10).ln() / LN3
    print(f"table top 10^10499: log_3 = {float(xt.lo):.2f}; onset is {'below' if x0.hi < xt.lo else 'ABOVE'} it, "
          f"by {float((xt - x0).lo) * 0.4771212547:.1f} decades" if x0.hi < xt.lo else "onset above the table top")


if __name__ == "__main__":
    main()
