"""Finite check of L1 (fine-scale transfer) on exact Syracuse laws, stdlib only.

syrac(n): exact law of Syrac(Z/3^n) via Tao's Lemma 1.12 (geometric series closed form).
L1: |sum_X c(X) P_n(X) - sum_X c(X) 3^(m-n) P_m(X mod 3^m)| <= B * osc_{m,n},
osc_{m,n} = sum_X |P_n(X) - 3^(m-n) * sum_{X' = X mod 3^m} P_n(X')|.
Bounds: n <= 5, all 1 <= m <= n, 200 random c with |c| <= 1 per (m, n), plus c = sign(...) (equality case).
"""
import random
from fractions import Fraction


def syrac(nmax: int) -> list[list[Fraction]]:
    laws = [[Fraction(1)]]
    for n in range(nmax):
        q, q1 = 3**n, 3 ** (n + 1)
        per = 2 * q
        denom = 1 - Fraction(1, 2**per)
        new = [Fraction(0)] * q1
        for x in range(q1):
            tot = Fraction(0)
            for a in range(1, per + 1):
                t = (pow(2, a, q1) * x) % q1
                if t % 3 == 1:
                    tot += Fraction(1, 2**a) * laws[n][((t - 1) // 3) % q]
            new[x] = tot / denom
        laws.append(new)
    return laws


def main() -> None:
    random.seed(1)
    laws = syrac(5)
    assert all(sum(L) == 1 for L in laws)
    # projectivity (1.23)
    for n in range(1, 6):
        for m in range(n + 1):
            proj = [Fraction(0)] * 3**m
            for X, p in enumerate(laws[n]):
                proj[X % 3**m] += p
            assert proj == laws[m]
    worst = Fraction(-1)
    for n in range(1, 6):
        for m in range(1, n + 1):
            Pn, Pm = laws[n], laws[m]
            sc = Fraction(3**m, 3**n)
            dev = [Pn[X] - sc * Pm[X % 3**m] for X in range(3**n)]
            osc = sum(abs(d) for d in dev)
            cs = [[Fraction(random.randint(-100, 100), 100) for _ in range(3**n)] for _ in range(200)]
            cs.append([Fraction(1 if d >= 0 else -1) for d in dev])
            for c in cs:
                lhs = abs(sum(ci * d for ci, d in zip(c, dev)))
                assert lhs <= osc
                worst = max(worst, lhs - osc)
            print(f"n={n} m={m} osc={float(osc):.4g}  m^6*osc={float(osc) * m**6:.4g}")
    print("L1 ok; max(LHS-B*osc) =", worst, "(0 = equality, attained by c = sign of deviation)")
    # negative control: drop the 3^(m-n) scale -> inequality fails
    n, m = 3, 1
    dev_bad = [laws[n][X] - laws[m][X % 3] for X in range(27)]
    osc = sum(abs(laws[n][X] - Fraction(1, 9) * laws[m][X % 3]) for X in range(27))
    print("control (scale dropped): |sum dev| =", float(abs(sum(dev_bad))), "> osc =", float(osc))


if __name__ == "__main__":
    main()
