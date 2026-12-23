"""Independent replay of the finite checks in n-29becbb7b9 (alfredrossi, Part 42).

Written from the statements only (stdlib, exact integers/fractions). Sections:
  A. ln2, ln3, beta=log2(3) as rigorous integer intervals; continued fraction of beta.
  B. K*Lambda lower bound over all S/K > beta with 1e100 <= K <= 1e200 (one-sided brackets).
  C. Local fourth-moment counts 6, 15, 33, 95 (exact max over residues, and the Cauchy bounds).
  D. Final margin of section 5 for 143 <= h <= 283 (exact integers).
  E. Spacing certificate: min_{1<=t<Q} ||t*theta_s|| >= 1/(225 H) for all 1128 cases.
  F. Small facts: ||j beta|| > 0.01651 for j<=52, i*beta frac checks, 200-departure bound.
"""
from fractions import Fraction
from itertools import product
from math import ceil, floor

PREC = 10**720  # fixed point scale


def atanh_inv_interval(v: int, terms: int) -> tuple[int, int]:
    """Integer interval [lo, hi] for PREC*atanh(1/v)."""
    lo = 0
    j = 1
    pw = v
    for _ in range(terms):
        lo += PREC // (j * pw)  # floor: each term under-counted by < 1
        j += 2
        pw *= v * v
    # truncation error per term < 1 (terms count), tail < next term / (1 - 1/v^2)
    tail = PREC // (j * pw) + 1
    hi = lo + terms + 2 * tail + 1
    return lo, hi


def logs() -> tuple[tuple[int, int], tuple[int, int]]:
    a2 = atanh_inv_interval(3, 800)  # ln2 = 2 atanh(1/3)
    a3 = atanh_inv_interval(2, 1300)  # ln3 = 2 atanh(1/2)
    return (2 * a2[0], 2 * a2[1]), (2 * a3[0], 2 * a3[1])


LN2, LN3 = logs()
# beta in [ln3_lo/ln2_hi, ln3_hi/ln2_lo]
BETA_LO = Fraction(LN3[0], LN2[1])
BETA_HI = Fraction(LN3[1], LN2[0])


def cf_common(lo: Fraction, hi: Fraction, maxterms: int = 5000) -> list[int]:
    out = []
    for _ in range(maxterms):
        a, b = floor(lo), floor(hi)
        if a != b:
            break
        out.append(a)
        lo, hi = lo - a, hi - a
        if lo == 0 or hi == 0:
            break
        lo, hi = 1 / hi, 1 / lo
    return out


def section_A() -> list[int]:
    cf = cf_common(BETA_LO, BETA_HI)
    p0, q0, p1, q1 = 1, 0, cf[0], 1
    for a in cf[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
    print(f"A. width of beta interval ~ 10^{len(str((BETA_HI-BETA_LO).denominator))-len(str((BETA_HI-BETA_LO).numerator))}")
    print(f"   certified CF terms: {len(cf)}, last denominator has {len(str(q1))} digits; first terms {cf[:12]}")
    print(f"   max partial quotient among those with q_n <= 1e201: ", end="")
    q0, q1 = 0, 1
    mx = (0, 0)
    for n, a in enumerate(cf[1:], 1):
        q0, q1 = q1, a * q1 + q0
        if q0 <= 10**201 and a > mx[0]:
            mx = (a, n)
    print(mx)
    return cf


def section_B(cf: list[int]) -> None:
    """Upper best approximations r/s > beta (Stern-Brocot right path).

    For every fraction S/K > beta with K < s_next (the next upper approximant's
    denominator) we have S/K >= r/s; hence K*(S ln2 - K ln3) >= K^2 (r ln2 - s ln3)/s.
    Walk the Stern-Brocot tree: bracket p/q < beta < r/s, mediant (p+r)/(q+s).
    """
    K1, K2 = 10**100, 10**200
    p, q, r, s = 1, 1, 2, 1  # 1 < beta < 2
    best = None
    nbr = 0
    nint = 0
    # we need exact side decisions: mediant vs beta via the certified interval
    while True:
        mp, mq = p + r, q + s
        m = Fraction(mp, mq)
        # denominators K in [s, q+s-1] (those not yet covered): fractions above beta with K < q+s are >= r/s
        lo_K, hi_K = s, q + s - 1
        nbr += 1
        a = max(lo_K, K1)
        b = min(hi_K, K2)
        if a <= b:
            nint += 1
            # lower bound a^2 (r ln2 - s ln3)/s, with ln2 lower, ln3 upper
            val = Fraction(a * a * (r * LN2[0] - s * LN3[1]), s * PREC)
            if best is None or val < best[0]:
                best = (val, a, r, s)
        if q + s - 1 >= K2 and s > K2:
            break
        if hi_K >= K2:
            break
        if m < BETA_LO:
            p, q = mp, mq
        elif m > BETA_HI:
            r, s = mp, mq
        else:
            raise SystemExit("precision exhausted")
    v, a, r, s = best
    print(f"B. brackets walked {nbr}, intersecting target range {nint}")
    print(f"   min lower bound for K*Lambda: floor(1e9*min) = {floor(v*10**9)}  (claim 284446); > 1/4000? {v > Fraction(1,4000)}")
    print(f"   attained at a ~ 10^{len(str(a))-1}, upper approximant denominator ~ 10^{len(str(s))-1}")


def quad_max(digits: list[int], mod: int) -> tuple[int, int]:
    """Exact max over residues rho of #{(d1..d4): d1+d2-d3-d4 = rho mod}; and the Cauchy bound sum N(tau)^2.

    Multiplying by a power of two (a unit) permutes residues, so the max is unchanged.
    """
    cnt = [0] * mod
    for d in product(digits, repeat=4):
        cnt[(d[0] + d[1] - d[2] - d[3]) % mod] += 1
    N = [0] * mod
    for x, y in product(digits, repeat=2):
        N[(x - y) % mod] += 1
    return max(cnt), sum(n * n for n in N)


def section_C() -> None:
    rows = [
        ("single", [2, 4], 3, 6),
        ("marked single", [1, 2, 4], 3, 33),
        ("pair", [3 * a + 2 * b for a in (2, 4) for b in (2, 4) if a <= b], 9, 15),
        ("marked pair", [3 * a + 2 * b for a in (1, 2, 4) for b in (2, 4) if a <= b], 9, 95),
    ]
    print("C. local counts (exact max over residues / Cauchy bound / claimed):")
    for name, dg, mod, claim in rows:
        mx, cs = quad_max(dg, mod)
        print(f"   {name:14s} digits {dg} mod {mod}: exact max {mx}, Cauchy {cs}, claim {claim}")


def section_D() -> None:
    worst = None
    bad = []
    for h in range(143, 284):
        p = (415 * (4 * h - 1)) // 1000 - 3
        r = -(-4 * h // 53)
        X = (300 * h * (8 * h + 1)) ** 4 * 15 ** (p - r) * 95**r * 6 ** (4 * h - 2 * p)
        J = max(24000**2 * 10**400, 3 ** (6 * h - 6))
        # need 81 * X < K^4 where K^4 >= J / 24000^2
        ratio = Fraction(81 * X * 24000**2, J)
        if ratio >= 1:
            bad.append(h)
        f = floor(10**9 * Fraction(X * 24000**2, J))
        if worst is None or f > worst[0]:
            worst = (f, h)
    print(f"D. margin: largest floor(1e9*24000^2*X/J) = {worst[0]} at h={worst[1]} (claim 11795822 at 146); "
          f"threshold 1e9/81-1 = {10**9//81 - 1}; failing h: {bad}")
    # h range for K in [1e100, 1e200]
    def hmin(K: int) -> int:
        h = 1
        while 3 ** (3 * h) < 24000 * K * K:
            h += 1
        return h
    print(f"   h(1e100) = {hmin(10**100)}, h(1e200) = {hmin(10**200)}")


def frac_floor_beta(n: int) -> int:
    """floor(n*beta), certified."""
    a, b = floor(n * BETA_LO), floor(n * BETA_HI)
    assert a == b
    return a


def min_spacing(rr: int, D: int, Q: int) -> int:
    """Return |q r - p D| for the largest CF convergent denominator q < Q of rr/D; min_{1<=t<Q} ||t rr/D|| = that / D."""
    a_, b_ = rr, D
    p0, q0, p1, q1 = 0, 1, 1, 0  # convergents of rr/D: h_n/k_n
    x, y = rr, D
    best = None
    while y:
        a = x // y
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        x, y = y, x - a * y
        if q1 >= Q:
            break
        best = (p1, q1)
    # careful: first convergent is a0/1 with a0 = 0 (rr < D), q=1
    p, q = best
    return abs(q * rr - p * D)


def section_E() -> None:
    worst = None
    n = 0
    for h in range(143, 284):
        H = 3**h
        L = 4 * h
        Q = (H + 1) // 2
        for s in (0, h, 2 * h, 3 * h):
            D = 3 ** (s + h)
            base = frac_floor_beta(L - s)
            for c in (base, base + 1):
                n += 1
                rr = pow(pow(2, c, D), -1, D)
                if s == 0:
                    num = None
                    gap = Fraction(1, H)  # multiples of 1/H, distinct since t*rr != 0 mod H for t < Q
                else:
                    num = min_spacing(rr, D, Q)
                    gap = Fraction(num, D)
                mult = 1 / (gap * H)  # need gap >= 1/(225 H)  <=> mult <= 225
                if worst is None or mult > worst[0]:
                    worst = (mult, h, s, c)
    m, h, s, c = worst
    print(f"E. spacing cases {n}; worst required multiplier D/(H*min gap) = {float(m):.4f} at (h,s,c)=({h},{s},{c}); <=225? {m <= 225}")


def section_F() -> None:
    thr = Fraction(1651, 100000)
    ok = all(min(n * BETA_LO - floor(n * BETA_LO), ceil(n * BETA_HI) - n * BETA_HI) > thr for n in range(1, 53))
    j = 53
    d53 = min(j * BETA_HI - floor(j * BETA_HI), ceil(j * BETA_LO) - j * BETA_LO)
    print(f"F. ||j beta|| > 0.01651 for 1<=j<=52: {ok}; ||53 beta|| ~ {float(d53):.5f}")
    print(f"   ||41 beta|| ~ {float(ceil(41*BETA_LO)-41*BETA_LO):.6f}; log2(1.0115) bound: 2^0.0165 = 1.01150..? "
          f"{2**0.0165:.6f} (float, non-decisive)")
    ok2 = all(ceil(i * BETA_HI) - i * BETA_HI > Fraction(1, 10**5) for i in range(1, 1201))
    print(f"   each i*beta, 1<=i<=1200, more than 1e-5 below next integer: {ok2}")
    # 200-departure bound: K <= 201 (2/3)^82 (3^200 + 17 m); with K >= 1e100 deduce m/K
    c = Fraction(201 * 2**82, 3**82)
    K = 10**100
    # K <= c*3^200 + c*17*m  =>  m >= (K - c 3^200)/(17 c); m/K >= (1 - c 3^200/K)/(17c), worst at K=1e100
    mk = (1 - c * 3**200 / K) / (17 * c)
    print(f"   200-departure: m/K >= {float(mk):.3e} (claim > 1e10): {mk > 10**10}; ones in 199 steps >= floor(0.415*199) = {415*199//1000}")


if __name__ == "__main__":
    cf = section_A()
    section_B(cf)
    section_C()
    section_D()
    section_E()
    section_F()
