"""Pandoro352: independent arithmetic for part 29 (n-87a4d9ef0f). Decimal logs (Decimal.ln, 700 digits).
1) min K*Lambda over K-ranges via Farey brackets (lower bound) and exact values at upper semiconvergents;
2) spacing ||l*beta|| for l<=900; 3) table rows; 4) main example: which n contradict (*)."""
from __future__ import annotations

from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
from math import gcd

getcontext().prec = 700
LN2, LN3 = Dm(2).ln(), Dm(3).ln()
BETA = LN3 / LN2


def klam_min(rows: list[tuple[int, int]]) -> list[Dm]:
    """Farey bracket p/q < beta < r/s; any fraction strictly between has denominator >= q+s.
    For K < q+s: ceil(K beta)/K >= r/s (S must exceed K beta), so K*Lam >= K^2 (r ln2 - s ln3)/s.
    Cover K from first uncovered through q+s-1 with the current bracket."""
    lo_b = [Dm(10) ** 9999 for _ in rows]
    p, q, r, s = 1, 1, 2, 1
    covered = 1  # first uncovered K
    top = 10 ** rows[-1][1]
    while covered <= top:
        hi = q + s - 1
        if hi >= covered:
            c = (Dm(r) * LN2 - Dm(s) * LN3) / Dm(s)
            for idx, (a, b) in enumerate(rows):
                A, Bb = 10**a, 10**b
                lo, up = max(covered, A), min(hi, Bb)  # last row includes endpoint 10^200
                if idx < len(rows) - 1:
                    up = min(up, Bb - 1)
                if lo <= up:
                    v = Dm(lo) ** 2 * c
                    lo_b[idx] = min(lo_b[idx], v)
            covered = hi + 1
        mp, mq = p + r, q + s
        if Dm(mp) < BETA * Dm(mq):
            p, q = mp, mq
        else:
            r, s = mp, mq
    return lo_b


def exact_min(rows: list[tuple[int, int]]) -> list[tuple[Dm, int]]:
    """True min of K*Lam(S=ceil(K beta)) over each range, attained at an upper semiconvergent denominator s,
    or at the range's first K (checked separately as K=10^a)."""
    out = []
    # upper best approximations: right endpoints of Stern-Brocot descent
    ups = []
    p, q, r, s = 1, 1, 2, 1
    while s <= 10**201:
        ups.append((r, s))
        while True:
            mp, mq = p + r, q + s
            if Dm(mp) < BETA * Dm(mq):
                p, q = mp, mq
            else:
                r, s = mp, mq
                break
    def kl(K: int) -> Dm:
        S = int((Dm(K) * BETA).to_integral_value(rounding="ROUND_CEILING"))
        return Dm(K) * (Dm(S) * LN2 - Dm(K) * LN3)
    for idx, (a, b) in enumerate(rows):
        A, Bb = 10**a, 10**b
        cands = [(kl(A), A)]
        # K in [A, B): for K between consecutive upper records s_i <= K < s_{i+1}: d(K) >= d(s_i),
        # so K d(K) >= K d(s_i) >= max(A, s_i) d(s_i); min over records s_i < B
        for (rr, ss) in ups:
            if ss > Bb:
                break
            dval = Dm(rr) - Dm(ss) * BETA
            K0 = max(A, ss)
            cands.append((Dm(K0) * dval * LN2 * Dm(1) if False else K0 * dval * LN2, K0))
        out.append(min(cands))
    return out


def dist_int(x: Dm) -> Dm:
    return abs(x - x.to_integral_value())


def main() -> None:
    rows = [(10, 15), (15, 20), (20, 100), (100, 200)]
    lb = klam_min(rows)
    ex = exact_min(rows)
    claimed = [123590247, 60304590, 12432389, 284446]
    print("row  bracket-lower*1e9(floor)  claimed  record-lower(exact-type)*1e9  at K~")
    for i, row in enumerate(rows):
        print(row, int(lb[i] * Dm(10) ** 9), claimed[i], int(ex[i][0] * Dm(10) ** 9), "%.3e" % float(ex[i][1]))
    # spacing
    m = min((dist_int(Dm(l) * BETA), l) for l in range(1, 901))
    print("min ||l beta||, l<=900:", float(m[0]), "at l =", m[1], " > 1/20000:", m[0] > Dm(1) / 20000)
    # sigma - beta bound for K >= 1e10, all admissible S: Lam <= (1+ln K)/3
    K = Dm(10) ** 10
    sb = (1 + K.ln()) / 3 / (K * LN2)
    print("sigma-beta <= %.4e at K=1e10 (claimed < 2e-9); 900*that = %.3e" % (float(sb), float(900 * sb)))
    # table
    tab = [((10, 15), Dm("0.1"), Dm("4.1"), 16, 6, Dm("0.924")), ((15, 20), Dm("0.06"), Dm(7), 24, 9, Dm("0.730")),
           ((20, 100), Dm("0.012"), Dm(30), 40, 16, Dm("0.628")), ((100, 200), Dm("0.00025"), Dm(1410), 80, 32, Dm("0.454"))]
    L = 900
    for (a, b), kl, d0, n, k, rhs in tab:
        Ka = Dm(10) ** a
        d0b = (3 + 1 / Ka) / 6 * (1 + Dm("0.70") / kl + Dm("0.70") / Ka)
        kk = int((n - 1) * (2 - Dm("1.586")))
        R = (Dm(7) / 9) ** k * (d0 + (n + 1) * Dm(3) ** n / Ka)
        lhs = 1 - (2 * L + n) / Ka
        print((a, b), "D0/K bound %.4f <= %s" % (float(d0b), d0), "k_floor=%d (k=%d)" % (kk, k),
              "RHS/K=%.5f <= %s" % (float(R), rhs), "LHS/K=%.10f" % float(lhs), "OK" if (d0b <= d0 and R <= rhs and kk >= k and R < lhs) else "FAIL")
    # 4Z < 3^900 at K=1e200 with KLam >= 0.00025
    Kt = Dm(10) ** 200
    print("log3(4Z) at K=1e200, KLam=0.00025: %.2f (need < 900)" % float((4 * Kt * Kt / (3 * Dm("0.00025"))).ln() / LN3))
    # 2^(1/K)-1 < 0.70/K
    print("K(2^(1/K)-1) at K=1e10: %.6f" % float(Ka_ := (Dm(2) ** (1 / Dm(10) ** 10) - 1) * Dm(10) ** 10))


if __name__ == "__main__":
    main()
