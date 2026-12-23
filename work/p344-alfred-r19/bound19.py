"""Pandoro344: independent outward-rounded replay of part 19 (n-590d5e847e), sections 1 and 4.

Written from the note's statements, not from the author's code. Decimal at 90 digits:
every quantity feeding the upper bound T is rounded up (ROUND_CEILING, exp bumped by
2 ulps), every quantity feeding the lower bound B is rounded down. 2^(+-theta) is the
exact rational 3^d / 2^floor(d beta); only exp(eta tau theta) needs beta, taken from an
enclosure [beta_lo, beta_hi] of width 1e-80.

Run: python3 -I bound19.py   (prints the table; ~1 min)
"""

from __future__ import annotations

from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal, localcontext
from fractions import Fraction

PREC = 90
UP = Context(prec=PREC, rounding=ROUND_CEILING)
DN = Context(prec=PREC, rounding=ROUND_FLOOR)


def exp_up(x: Decimal) -> Decimal:
    with localcontext(UP):
        y = x.exp()
        return y.next_plus().next_plus()


def exp_dn(x: Decimal) -> Decimal:
    with localcontext(DN):
        y = x.exp()
        return y.next_minus().next_minus()


def q_up(f: Fraction) -> Decimal:
    return UP.divide(Decimal(f.numerator), Decimal(f.denominator))


def q_dn(f: Fraction) -> Decimal:
    return DN.divide(Decimal(f.numerator), Decimal(f.denominator))


# ln2, ln3, beta enclosures (Decimal ln is correctly rounded; widen by 1e-85)
with localcontext(Context(prec=100)):
    LN2 = Decimal(2).ln()
    LN3 = Decimal(3).ln()
    BETA = LN3 / LN2
EPS = Decimal("1e-85")
LN2_LO, LN2_HI = LN2 - EPS, LN2 + EPS
LN3_LO, LN3_HI = LN3 - EPS, LN3 + EPS
B_LO, B_HI = BETA - Decimal("1e-80"), BETA + Decimal("1e-80")
assert Decimal("1.58496250072115618") < B_LO and B_HI < Decimal("1.58496250072115619")


def floor_dbeta(d: int) -> int:
    lo, hi = d * B_LO, d * B_HI
    f = int(lo.to_integral_value(rounding=ROUND_FLOOR))
    assert f == int(hi.to_integral_value(rounding=ROUND_FLOOR))
    return f


def section1() -> None:
    Ss, Ks = 114208327604, 72057431991
    L = (103768467013, 65470613321)
    R = (10439860591, 6586818670)
    print("L+R == (S*,K*):", (L[0] + R[0], L[1] + R[1]) == (Ss, Ks))
    print("det(L,R) =", L[0] * R[1] - L[1] * R[0])
    with localcontext(Context(prec=100)):
        lam = Ss * LN2_LO - Ks * LN3_HI
        print("S* ln2 - K* ln3 >=", +lam, " > 5.5108e-12:", lam > Decimal("5.5108e-12"))
        width = 1 / (3 * Decimal(2) ** 71 * LN2_LO)  # upper end of interval above beta
        top = BETA + width
        def rat(v):
            return Decimal(v[0]) / Decimal(v[1])
        print("L ratio < beta:", rat(L) < B_LO, " R ratio > beta+1/(3 2^71 ln2):", rat(R) > top)
        L2R = (L[0] + 2 * R[0], L[1] + 2 * R[1])
        print("L+2R above interval:", rat(L2R) > top)
        twoLR = (2 * L[0] + R[0], 2 * L[1] + R[1])
        print("2L+R =", twoLR, " in interval:", B_HI < rat(twoLR) < top,
              " below S*/K*:", rat(twoLR) < Decimal(Ss) / Ks,
              " K/K* =", +(Decimal(twoLR[1]) / Ks))
        print("S*/K* in interval:", B_HI < Decimal(Ss) / Ks < top)
        dmin = min(min(abs(d * BETA - (d * BETA).to_integral_value(rounding=ROUND_FLOOR)),
                       abs((d * BETA).to_integral_value(rounding=ROUND_CEILING) - d * BETA))
                   for d in range(1, 43))
        print("min_{1<=d<=42} ||d beta|| =", +dmin)


def T_upper(X: Fraction, eta: Fraction, tau: Fraction, gam: Fraction, n: int = 42,
            delta: Fraction = Fraction(1, 10**15)) -> tuple[Decimal, int, int]:
    c = gam - Fraction(586, 1000) * tau
    assert c > 0
    I = 26 + -(-(n * (1 - gam)) // tau)  # ceil
    I = int(I)
    J = I + 25
    etaD_up, etaD_dn = q_up(eta), q_dn(eta)
    et_up = q_up(eta * tau)
    et_dn = q_dn(eta * tau)
    three_n = 3**n
    total = Decimal(0)
    cache_mid: dict[tuple[int, int], Decimal] = {}
    for t in range(n + 1):
        def theta_lo_hi(j: int) -> tuple[Decimal, Decimal, int]:
            d = j - t
            f = floor_dbeta(d)
            return d * B_LO - f, d * B_HI - f, f
        th0_lo, _, _ = theta_lo_hi(0)
        V = [Decimal(0)] * (J + 1)
        for h in range(I + 1):
            # upper bound of exp(-eta tau (h+theta_0)): round the product down, then negate
            V[h] = exp_up(-DN.multiply(et_dn, DN.add(Decimal(h), th0_lo)))
        for j in range(n):
            if j == t:
                for h in range(1, J + 1):
                    V[h] = Decimal(0)
            d = j - t
            f = floor_dbeta(d)
            W = [Decimal(0)] * (J + 1)
            for h in range(J + 1):
                if V[h] == 0:
                    continue
                key = (d, h)
                if key not in cache_mid:
                    # 2^{-h-theta} = 2^{f-h} / 3^d exactly
                    val = Fraction(2) ** (f - h) / Fraction(3) ** d
                    cache_mid[key] = exp_up(q_up(eta * val))
                W[h] = UP.multiply(V[h], cache_mid[key])
            b = floor_dbeta(d + 1) - f
            # suffix sums: V[g] = sum_{h >= max(0, g-b+1)} W[h]
            suf = [Decimal(0)] * (J + 2)
            for h in range(J, -1, -1):
                suf[h] = UP.add(suf[h + 1], W[h])
            V = [suf[max(0, g - b + 1)] if max(0, g - b + 1) <= J else Decimal(0) for g in range(J + 1)]
        if t == n:
            for h in range(1, J + 1):
                V[h] = Decimal(0)
        _, thn_hi, fn = theta_lo_hi(n)
        dn = n - t
        for h in range(26):
            if V[h] == 0:
                continue
            e1 = exp_up(UP.multiply(et_up, UP.add(Decimal(h), thn_hi)))
            two_r = Fraction(2) ** h * Fraction(3) ** dn / Fraction(2) ** fn  # 2^{r_n} exact
            Cg = eta * n * c * (1 - delta) * 2 * three_n / (X * two_r)
            # G = 1/(1-exp(-Cg)), upper: need exp(-Cg) upper
            em = exp_up(-q_dn(Cg))
            with localcontext(UP):
                denom = DN.subtract(Decimal(1), em)
                G = UP.divide(Decimal(1), denom)
                total = UP.add(total, UP.multiply(UP.multiply(V[h], e1), G))
    # prefactor: check exp(eta (n+tau+nc) delta) <= 1+1e-11 and apply 1+1e-11
    pre_need = exp_up(q_up(eta * (n + tau + n * c) * delta))
    assert pre_need <= Decimal("1.00000000001")
    total = UP.multiply(total, Decimal("1.00000000001"))
    return total, I, J


def B_lower(X: Fraction, eta: Fraction, gam: Fraction, n: int = 42) -> Decimal:
    Ks = 72057431991
    xi = X * 3 * Fraction(55108, 10**16) / Ks  # xi = X/P exactly
    a = exp_dn(q_dn(eta * n * xi))
    b = exp_up(q_up(eta * n * gam))
    return DN.multiply(Decimal(Ks), DN.subtract(a, b)), xi


ROWS = [
    (Fraction(2**71), "2^71", "1.86", ".29", ".49", "1.078803e33", "1.696157e29"),
    (Fraction(26 * 10**20), "2.60e21", "2.40", ".22", ".55", "4.561793e38", "9.285080e36"),
    (Fraction(27 * 10**20), "2.70e21", "2.82", ".17", ".58", "2.201523e43", "5.222181e42"),
    (Fraction(273 * 10**19), "2.73e21", "2.92", ".17", ".58", "3.085596e44", "1.648098e44"),
    (Fraction(2753 * 10**18), "2.753e21", "2.96", ".16", ".59", "8.879470e44", "9.076272e44"),
]

if __name__ == "__main__":
    section1()
    for X, xs, e, ta, g, Tn, Bn in ROWS:
        eta, tau, gam = Fraction(e), Fraction(ta), Fraction(g)
        T, I, J = T_upper(X, eta, tau, gam)
        B, xi = B_lower(X, eta, gam)
        print(f"X={xs} I={I} J={J} xi={float(xi):.6f} c={float(gam - Fraction(586,1000)*tau):.4f}"
              f"  T<= {T:.7e} (note {Tn})  B>= {B:.7e} (note {Bn})  T/B <= {UP.divide(T, B):.6f}")
