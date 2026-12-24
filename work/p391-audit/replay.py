"""Pandoro391 audit of n-4b1ba8f822 (Dingus185): exact replay of Theorem P, the M^C spacing lemmas,
and an independent Lemma D decoder check.  stdlib only.  Run: python3 -I replay.py [--quick]

Written from the note's statements, not from work/d185-preexit/check.py.
T(x) = x/2 (x even), (3x+1)/2 (x odd) on all integers.  a = log2 3, c = 1 - 1/a.
Hypotheses taken as given (they are the theorem's hypotheses): Live (T^i V >= n/2, i <= J) and no drop
(q_i < q_J + kappa for i <= J, and q_J >= d - kappa + 1 since q_J is an integer).
"""

from __future__ import annotations

import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

getcontext().prec = 90
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
A = LN3 / LN2
C1 = 1 - 1 / A
QUICK = "--quick" in sys.argv


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def dlog2(x: Fr | int) -> Decimal:
    x = Fr(x)
    # log2 of a positive rational, via bit lengths to keep Decimal conversions small
    p, q = x.numerator, x.denominator
    sp = max(p.bit_length() - 200, 0)
    sq = max(q.bit_length() - 200, 0)
    return (Decimal(p >> sp).ln() - Decimal(q >> sq).ln()) / LN2 + sp - sq


def clog2_pow(h: int, e: int) -> int:
    """least k with 2^k >= h^e  (kappa = ceil(e log2 h))."""
    t = h**e
    k = t.bit_length() - 1
    return k if (1 << k) >= t else k + 1


def m_layer(h: int, J: int) -> int:
    """m = ceil((J - log2(243/64) - (a-1)h - 1)/a)  <=>  least m with 3^(m+h+5) >= 2^(J+h+5)."""
    m = int((Decimal(J) - (Decimal(243) / 64).ln() / LN2 - (A - 1) * h - 1) / A) - 2
    while 3 ** (m + h + 5) < 2 ** (J + h + 5):
        m += 1
    assert 3 ** (m - 1 + h + 5) < 2 ** (J + h + 5)
    return m


def grid_ends(h: int, J: int) -> tuple[int, int]:
    lo, hi = 243 << J, 486 << J
    inv = pow(2, -h, 243)
    r = (17 * inv) % 243
    wmin = lo + ((r - lo) % 243)
    wmax = hi - 1 - ((hi - 1 - r) % 243)
    assert (pow(2, h, 243) * wmin) % 243 == 17 and (pow(2, h, 243) * wmax) % 243 == 17
    return wmin, wmax


def n_of(h: int, w: int) -> int:
    k, rem = divmod((w << h) - 17, 243)
    assert rem == 0
    return 4 * (10 + 144 * k) - 1


class Ctx:
    def __init__(self, h: int, J: int, D: int, w: int):
        self.h, self.J, self.D, self.w = h, J, D, w
        self.kappa = clog2_pow(h, 12)
        self.Lam = self.kappa + D
        self.s = m_layer(h, J) + D
        self.V1 = 3 ** (h + 2) * w  # V + 1
        self.V = self.V1 - 1
        self.n = n_of(h, w)

    def ub3(self, d: int, R: int, vabs: Fr) -> Fr:
        """rigorous upper bound for 3^{q_J} (no Live needed): see module doc / audit README."""
        J, V1 = self.J, self.V1
        x = R - J
        TJX = Fr(V1 * 2**x - 3**x, 3**x)  # (V+1)(2/3)^{R-J} - 1  <=  T^J X
        Xmin = Fr(V1 * 2**R - 3**R, 3**R)  # (V+1)(2/3)^R - 1  <=  every T^i X, i <= R
        assert TJX > 0 and Xmin > 0
        eps = Fr(J) / (3 * Xmin)
        return Fr(3**self.s) * (V1 + 3**d * vabs) / (2**J * (1 - eps) * TJX)

    def qmax(self, d: int, R: int, vabs: Fr) -> int:
        ub = self.ub3(d, R, vabs)
        q = int(dlog2(ub) / A) + 1
        while Fr(3) ** q > ub if q >= 0 else Fr(1, 3**-q) > ub:
            q -= 1
        return q

    def feasible(self, d: int, R: int, vabs: Fr) -> bool:
        return self.qmax(d, R, vabs) >= d - self.kappa + 1

    def bound3(self, d: int, R: int, vabs: Fr) -> tuple[Fr, Fr, Fr, int]:
        """(term1+term2, term3, total) for |2^R - 3^g| at a feasible (d, R)."""
        J, V, V1, n = self.J, self.V, self.V1, self.n
        q = self.qmax(d, R, vabs)
        t1 = Fr(2**R, V1)
        t2 = Fr(2**R * V) * 3**d * vabs / (V1 * (V1 - 3**d * vabs))  # uses 3^g <= 2^R V/(V+1-3^d|v|)
        early = Fr(4) * Fr(3) ** (q + self.kappa) / (3 * n)  # note: T^i X >= n 3^{-q_J-kappa}/4, i <= J
        late_min = Fr(V1 * 2 ** (R - J - 1) - 3 ** (R - J - 1), 3 ** (R - J - 1))
        late = 1 / (3 * late_min)
        t3 = Fr(2**R) * R * max(early, late)
        return t1 + t2, t3, t1 + t2 + t3, q


def vmax(b: int, umax: int) -> Fr:
    return Fr(3**b * (umax + 1), 2**b) - 1


def umax_of(h: int) -> int:
    u = 0
    while (u + 1) ** 10 <= h**3:
        u += 1
    return u


FAIL: list[str] = []


def ok(cond: bool, msg: str) -> None:
    if not cond:
        FAIL.append(msg)


# ------------------------------------------------------------------ part A: Theorem P, envelope
def theorem_p_envelope(h: int, J: int, D: int, which: str) -> dict:
    wmin, wmax = grid_ends(h, J)
    w = wmin if which == "min" else wmax
    cx = Ctx(h, J, D, w)
    um = umax_of(h)
    vab = vmax(h - 19, um)  # worst |v| over b <= h-19, |u| <= h^0.3
    a_lam3 = A * cx.Lam + 3
    res = {"h": h, "J": J, "D": D, "w": which, "kappa": cx.kappa, "Lam": cx.Lam, "dmax": None, "minRJh": None,
           "worst_ratio3_300": None, "worst_t3_202": None, "worst_t12": None, "h51": None, "nfeas": 0}
    dtop = h + 2 if h <= 400 else int(A * cx.Lam) + 60
    worst300 = Decimal(-10**9)
    worst202 = Decimal(-10**9)
    worst12 = Decimal(-10**9)
    worst51 = Decimal(-10**9)
    infeasible_run = 0
    for d in range(21, dtop + 1):
        Rmax = h + J + d + 7
        if not cx.feasible(d, Rmax, vab):
            infeasible_run += 1
            if h > 400 and infeasible_run > 40:
                break
            continue
        ok(infeasible_run == 0 or res["dmax"] is None, f"feasible set in d not an interval h={h} d={d}")
        res["dmax"] = d
        # claim (1): d < a*Lam + 3  <=>  2^(d-3) < 3^Lam
        ok(Fr(2) ** (d - 3) < 3**cx.Lam, f"(1) fails h={h} J={J} D={D} d={d}")
        # minimal feasible R (feasibility monotone in R; verified on the fly for small h)
        lo, hi = J + 1, Rmax
        if not cx.feasible(d, lo, vab):
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if cx.feasible(d, mid, vab):
                    hi = mid
                else:
                    lo = mid
            Rmin = hi
        else:
            Rmin = lo
        ok(100 * (Rmin - J - h) > -271 * cx.Lam, f"(2) fails h={h} d={d} R={Rmin}")
        mr = Rmin - J - h
        res["minRJh"] = mr if res["minRJh"] is None else min(res["minRJh"], mr)
        Rs = range(Rmin, Rmax + 1) if (h <= 150 and not QUICK) else (Rmin, Rmax)
        for R in Rs:
            ok(cx.feasible(d, R, vab), f"feasibility not monotone in R h={h} d={d} R={R}")
            res["nfeas"] += 1
            t12, t3, tot, q = cx.bound3(d, R, vab)
            # intermediate claims of the note
            l12 = dlog2(max(t12 - 1, Fr(1, 10**30))) - (Decimal(1e-4).ln() / LN2 + d * (Decimal(6).ln() / LN2)
                                                        + Decimal("0.3") * Decimal(h).ln() / LN2)
            worst12 = max(worst12, l12)
            l3 = dlog2(t3) - (dlog2(Fr(202, 100) * R) + (d + cx.Lam) * LN3 / LN2)
            worst202 = max(worst202, l3)
            # final claims: total <= 300 h 2^{4.1 Lam}  and  <= h^51
            lt = dlog2(tot)
            worst300 = max(worst300, lt - (dlog2(300 * h) + Decimal("4.1") * cx.Lam))
            worst51 = max(worst51, lt - 51 * Decimal(h).ln() / LN2)
            # nonzero and q_J consistency with the note's real-valued bound
            ok(Decimal(q) < cx.D - Decimal("0.845") + C1 * (R - J - h) + Decimal("0.01"),
               f"q_J exceeds note bound h={h} d={d} R={R} q={q}")
    res.update(worst_ratio3_300=float(worst300), worst_t3_202=float(worst202), worst_t12=float(worst12),
               h51=float(worst51), a_lam3=float(a_lam3))
    ok(worst300 <= 0, f"(3) 300h2^4.1L fails h={h} J={J} D={D} margin {float(worst300):.3f}")
    ok(worst202 <= 0, f"2.02 R 3^(d+Lam) fails h={h} J={J} D={D}")
    ok(worst12 <= 0, f"1+1e-4 6^d h^.3 fails h={h} J={J} D={D}")
    return res


# ------------------------------------------------------------------ part A2: actual donors (b,u)
def theorem_p_donors(h: int, J: int, D: int) -> dict:
    wmin, _ = grid_ends(h, J)
    cx = Ctx(h, J, D, wmin)
    um = umax_of(h)
    tot = feas = 0
    worst = Decimal(-10**9)
    for u in range(-um, um + 1):
        v, t = u, 0
        for b in range(0, h - 18):
            # state after b steps: v_b = v, t_b = t
            d = h + 2 - t
            tot += 1
            Rmax = min(h + J + d + 7, 2 * h + J + 9 - b)
            if Rmax > J and cx.feasible(d, Rmax, Fr(abs(v))):
                feas += 1
                ok(Fr(2) ** (d - 3) < 3**cx.Lam, f"donor (1) fails h={h} b={b} u={u}")
                _, _, bt, _ = cx.bound3(d, Rmax, Fr(abs(v)))
                worst = max(worst, dlog2(bt) - (dlog2(300 * h) + Decimal("4.1") * cx.Lam))
            if v % 2:
                t += 1
            v = T(v)
    ok(worst <= 0, f"donor (3) fails h={h}")
    return {"h": h, "J": J, "D": D, "donors": tot, "feasible": feas, "margin300": float(worst)}


# ------------------------------------------------------------------ part A3: constants, log domain, large h
def constants_large_h() -> dict:
    out: dict = {}
    # P1 margin: D - 0.845 - c h - (s - J/a) = 1 + (log2(243/64)+1)/a - 1 - 0.845 - (m - x) = K - (m - x)
    K = (((Decimal(243) / 64).ln() / LN2 + 1) / A) - Decimal("0.845") - 1 + 1
    out["P1_min_margin(m-x->1)"] = float(K - 1)
    # P2: d < a(Lam - 0.845 + 7c) = a Lam + a(7c - 0.845)
    out["P2_offset(<3 needed)"] = float(A * (7 * C1 - Decimal("0.845")))
    out["P3_1/c(<2.71 needed)"] = float(1 / C1)
    out["P7_const(<2.02 needed)"] = float(Fr(4, 1728) and Decimal(4) / 1728 * Decimal(3) ** (7 - Decimal("0.845")))
    out["log2(6^a)=a(a+1)"] = float(A * (A + 1))
    # P9: 300 h 2^{4.1 Lam} <= h^51 threshold per D (Lam = ceil(12 log2 h) + D)
    th = {}
    for D in (0, 8, 16, 30):
        lo, hi = 2, 10**80
        def good(h: int) -> bool:
            lam = clog2_pow(h, 12) + D if h < 10**7 else int(12 * Decimal(h).ln() / LN2) + 1 + D
            return dlog2(300 * h) + Decimal("4.1") * lam <= 51 * Decimal(h).ln() / LN2
        # find the last bad h by bisection on the monotone envelope 300*2^{4.1(D+1)} h^{50.2} <= h^51
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if dlog2(300 * mid) + Decimal("4.1") * (12 * Decimal(mid).ln() / LN2 + 1 + D) <= 51 * Decimal(mid).ln() / LN2:
                hi = mid
            else:
                lo = mid
        th[D] = f"{Decimal(hi):.3e}"
        ok(good(hi * 2), f"P9 threshold check D={D}")
    out["P9_h_threshold_for_h^51"] = th
    return out


# ------------------------------------------------------------------ part B: orbit identities, exact
def orbit_identities() -> int:
    import random
    rnd = random.Random(391)
    cnt = 0
    for _ in range(400):
        X = rnd.randrange(1, 10**12)
        R = rnd.randrange(1, 70)
        xs = [X]
        for _ in range(R):
            xs.append(T(xs[-1]))
        S = sum(x & 1 for x in xs[:R])
        rho = 2**R * xs[R] - 3**S * X
        bound = Fr(2**R * xs[R]) * sum(Fr(1, 3 * xs[i]) for i in range(R) if xs[i] & 1)
        ok(0 <= rho <= bound, f"rho bound X={X} R={R}")
        for i in range(R + 1):
            ok((xs[i] + 1) * 3 ** (R - i) >= (xs[R] + 1) * 2 ** (R - i), f"growth bound X={X} i={i}")
        # the (2^R - 3^g)(V+1) identity with V := T^R X, V+1 = 3^d (X - v) for a chosen split
        d = rnd.randrange(0, 5)
        Vp1 = xs[R] + 1
        v = X - Fr(Vp1, 3**d)
        g = S - d
        lhs = (Fr(2) ** R - Fr(3) ** g) * Vp1
        rhs = 2**R + Fr(3) ** S * v + rho
        ok(lhs == rhs, f"identity X={X} R={R}")
        cnt += 1
    return cnt


# ------------------------------------------------------------------ part C: Lemma D by explicit decoding
def pv(x: int, n: int) -> list[int]:
    out = []
    for _ in range(n):
        out.append(x & 1)
        x = T(x)
    return out


_TAB: dict[int, dict[tuple[int, ...], int]] = {}


def from_pv(bits: list[int]) -> int:
    """the residue r mod 2^len with parity vector bits (Terras bijection), via a full table per length."""
    k = len(bits)
    if k not in _TAB:
        tab = {tuple(pv(r, k)): r for r in range(1 << k)}
        assert len(tab) == 1 << k  # Terras: parity vectors of length k <-> residues mod 2^k
        _TAB[k] = tab
    return _TAB[k][tuple(bits)]


def lemma_d(J: int, d: int, v: int, j1: int, kappa: int, mutate: bool = False) -> tuple[int, int]:
    """(words of the domain decoded back exactly, domain size) for the segment map of Lemma D."""
    mod = 1 << J
    inv = pow(3, -d, mod)
    dom = good = 0
    for Vr in range(mod):
        X = ((Vr + 1) * inv + v) % mod
        a, b = pv(Vr, J), pv(X, J)
        diff, j2 = 0, None
        for j in range(j1, J):
            diff += b[j] - a[j]
            if diff == kappa:
                j2 = j + 1
                break
        if j2 is None:
            continue
        dom += 1
        img = a[:j1] + b[j1:j2] + a[j2:]
        assert sum(img) == sum(a) + kappa
        # decode from img alone
        Vp = from_pv(img[:j1])  # V mod 2^j1
        k, diff, jj = j1, 0, None
        target = kappa - 1 if (mutate and kappa > 1) else kappa  # broken decoder stops one level early
        while k < J:
            Xk_mod = ((Vp + 1) * pow(3, -d, 1 << k) + v) % (1 << k) if k else 0
            Xk1 = from_pv(pv(Xk_mod, k) + img[k : k + 1])  # X mod 2^(k+1)
            Vp = (3**d * (Xk1 - v) - 1) % (1 << (k + 1))  # V mod 2^(k+1)
            diff += pv(Xk1, k + 1)[k] - pv(Vp, k + 1)[k]
            k += 1
            if diff == target:
                jj = k
                break
        if jj is not None and from_pv(pv(Vp, jj) + img[jj:]) == Vr:
            good += 1
    return good, dom


def lemma_d_run() -> tuple[int, int, int, int]:
    cases = good = 0
    J = 13 if not QUICK else 11
    for d in (3, 8):
        for v in (-5, 4):
            for kappa in (1, 4):
                for j1 in (0, 5, 9):
                    dec, dom = lemma_d(J, d, v, j1, kappa)
                    cases += 1
                    good += dec == dom and dom > 0
    bad, bdom = lemma_d(J, 3, -5, 0, 4, mutate=True)
    ok(bad < bdom, "broken decoder not rejected")
    return cases, good, bad, bdom


# ------------------------------------------------------------------ part D: M^C spacing lemmas, C = 52
def spacing_c52() -> dict:
    C = 52
    out: dict = {}
    q0 = next(q for q in range(2, 5000) if all(2**k > (2 * k) ** C for k in range(q, q + 50)))
    out["least q with 2^q>(2q)^52 (claim <=522)"] = q0
    ok(q0 <= 522, "q0 > 522")
    # all g >= 2: g 2^{(q-1)(g-1)} > (gq)^52 for q in [522, 1200], g <= 80, then ratio argument
    for q in range(522, 1201, 7):
        for g in range(2, 81):
            ok(g * 2 ** ((q - 1) * (g - 1)) > (g * q) ** C, f"N_C case1 q={q} g={g}")
    ok(Fr(3, 2) ** (C - 1) < 2 ** (522 - 1), "ratio step for g->g+1")
    # min |q theta - p| over 1<=q<522, theta = log_3 2
    th = LN2 / LN3
    best = min((abs(q * th - round(q * th)), q) for q in range(1, 522))
    out["delta=min_{q<522}|q th - p|"] = (float(best[0]), best[1])
    ok(best[0] > Decimal("0.00092"), "delta too small")
    # Lemma 0_C precondition and the case-2 contradiction at M >= 600 (monotone beyond)
    m0 = next(M for M in range(100, 3000) if all(M2**C <= 2 ** (M2 - 1) for M2 in range(M, M + 60)))
    out["least M with M^52<=2^(M-1)"] = m0
    lhs = Decimal(2) * Decimal(600) ** C / (Decimal(2) ** 600 * LN3)
    ok(best[0] > lhs, "case2 at M=600")
    m1 = next(M for M in range(100, 3000) if all(4 * M2 ** (C + 1) <= 2**M2 for M2 in range(M, M + 60)))
    out["least M with 4M^53<=2^M (claim 473)"] = m1
    # exact scan of B_52 near 466 and up to 6000 (quick: 2000)
    top = 2000 if QUICK else 6000
    inB = []
    for M in range(400, top + 1):
        qc = int(M * th)
        p2 = 1 << M
        lim = M**C
        if any(abs(3**Q - p2) <= lim for Q in (qc - 1, qc, qc + 1, qc + 2) if Q >= 1):
            inB.append(M)
    out["B_52 in [400,top]: max"] = max(inB)
    out["B_52 contiguous from 400"] = inB == list(range(400, max(inB) + 1))
    ok(max(inB) <= 466, "B_52 element above 466")
    return out


# ------------------------------------------------------------------ part E: section-4 range with Theorem P's actual bound
def range_with_actual_bound() -> dict:
    out = {}
    th = LN2 / LN3
    for D in (8, 16, 30):
        first_ok = None
        bad = []
        for h in range(60, 1201 if not QUICK else 400):
            kap = clog2_pow(h, 12)
            lam = kap + D
            half = Fr(271, 100) * lam + 10
            lo = 5 * h - int(half)  # |R - 5h| < half
            hi = 5 * h + int(half)
            if Fr(5 * h) - half <= 466:
                continue
            first_ok = first_ok or h
            bound_log = dlog2(300 * h) + Decimal("4.1") * lam
            for R in range(max(lo, 1), hi + 1):
                if not abs(Fr(R - 5 * h)) < half:
                    continue
                qc = int(R * th)
                for g in (qc - 1, qc, qc + 1, qc + 2):
                    if g >= 1:
                        diff = abs(2**R - 3**g)
                        if dlog2(diff) <= bound_log:
                            bad.append((h, R, g))
        last_bad = max((b[0] for b in bad), default=None)
        out[D] = {"first h with 5h-2.71Lam-10>466": first_ok, "nhits": len(bad), "last bad h": last_bad}
        if D <= 16:
            ok(not bad, f"range claim fails with actual bound D={D}: {bad[:3]}")
    # abs_gap chain for 1200 <= h <= 1.4e18: 1.2e-19 * 2^{5h - half} > 300 h 2^{4.1 Lam}, check at log-spaced h
    worst = None
    for D in (8, 16, 30):
        h = 1200
        while h <= 14 * 10**17:
            lam = int(12 * Decimal(h).ln() / LN2) + 1 + D
            half = Decimal("2.71") * lam + 10
            lhs = Decimal("1.2e-19").ln() / LN2 + 5 * h - half
            rhs = dlog2(300 * h) + Decimal("4.1") * lam
            m = lhs - rhs
            worst = m if worst is None else min(worst, m)
            ok(m > 0, f"abs_gap chain fails h={h} D={D}")
            h = h * 11 // 10 + 1
    out["abs_gap_chain_min_margin_log2"] = float(worst)
    return out


def main() -> None:
    hs = [100, 150, 200, 300, 500, 800] if QUICK else [100, 150, 200, 300, 500, 800, 1200, 2000]
    print("A. Theorem P envelope (worst |v| over b<=h-19, |u|<=h^0.3), w at both grid ends")
    for h in hs:
        L = (h - 1).bit_length()
        for J in (4 * h, 4 * h - 67 * L):
            if J < 2 * h:
                continue
            for D in (8, 30):
                for which in (("min", "max") if h <= 300 else ("min",)):
                    r = theorem_p_envelope(h, J, D, which)
                    print(f"  h={h} J={J} D={D} w={which} kap={r['kappa']} Lam={r['Lam']} feas_d<={r['dmax']}"
                          f" (aLam+3={r['a_lam3']:.1f}) min(R-J-h)={r['minRJh']} (-2.71Lam={-2.71*r['Lam']:.0f})"
                          f" log2 margins: 300h2^4.1L {r['worst_ratio3_300']:.1f}, 2.02R3^(d+L) {r['worst_t3_202']:.2f},"
                          f" t12 {r['worst_t12']:.1f}, vs h^51 {r['h51']:+.1f}")
    print("A2. actual donors (b,u), exact v and d")
    for h in (100, 200, 300):
        print("  ", theorem_p_donors(h, 4 * h, 8))
    print("A3. constants (log domain)")
    for k, v in constants_large_h().items():
        print("  ", k, v)
    print("B. orbit identities, exact:", orbit_identities(), "cases")
    cases, good, bad, bdom = lemma_d_run()
    print(f"C. Lemma D explicit decoder: {good}/{cases} cases decode every domain word (nonempty domains);"
          f" broken decoder (stop at kappa-1) recovers {bad}/{bdom}")
    print("D. M^C spacing, C=52")
    for k, v in spacing_c52().items():
        print("  ", k, v)
    print("E. section-4 range with Theorem P's actual bound 300h 2^{4.1 Lam}")
    for k, v in range_with_actual_bound().items():
        print("  ", k, v)
    print("FAILURES:", len(FAIL))
    for f in FAIL[:20]:
        print("  ", f)


if __name__ == "__main__":
    main()
