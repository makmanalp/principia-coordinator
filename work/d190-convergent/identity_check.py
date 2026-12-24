"""Exact check of the rank-step identity and of the convexity criterion (Lambda > 0 shapes).

(1) For u S = 1 + v K:  2^v Y(n+1) = 3^u Y(n) + G(n),  G(n) = sum_{m<u} 3^(u-1-m) F(n + m S)  (F extended by F(n+K) = 2F(n)).
    Checked in integers on Yc = c * Y for every rank n and every sampled word, both signs of c.
(2) E(n) = (theta-1) D(n) + (theta/3) 2^(n/K) beta(n),  theta = 3^u/2^v,
    beta(n) = sum_{m<u} e^(m Lambda/K) 2^(-r_m/K) dF(r_m);  and beta(n) > -beta* implies E(n) > 0,
    beta* = (theta-1)^2 K / (2 theta ln2 (e^Lambda - 1)).   Floats against the exact E.
python3 -I identity_check.py
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from twolevel import Shape


def rank_values(sh: Shape, f: list[int]) -> list[int]:
    K = sh.K
    y = sh.horner(f)
    out = [0] * K
    for i in range(K):
        out[sh.rank[i]] = y
        y = (3 * y + sh.c * f[i]) >> sh.w[i]
    return out


def main() -> None:
    checked = 0
    for K, S in [(5, 8), (12, 19), (41, 65), (53, 84), (306, 485), (47, 75), (665, 1054)]:
        sh = Shape(K, S)
        u = sh.u
        v = (u * S - 1) // K
        assert u * S == 1 + v * K
        worst = 0.0
        viol = 0
        for seed in range(6):
            f = sh.greedy_word(seed, None if seed % 2 else 2.0)
            assert sh.admissible(f)
            F = sh.by_rank(f)
            Y = rank_values(sh, f)

            def Fx(n: int) -> int:
                return F[n % K] << (n // K)

            def Yx(n: int) -> int:
                return Y[n % K] << (n // K)

            for n in range(K):
                G = sum(3 ** (u - 1 - m) * Fx(n + m * S) for m in range(u))
                assert (Yx(n + 1) << v) == 3**u * Yx(n) + sh.c * G, (K, S, n)
                checked += 1
            if sh.lam > 0:
                lam = sh.lam
                theta = 3.0**u / 2.0**v if u < 600 else math.exp(u * math.log(3) - v * math.log(2))
                bstar = (theta - 1) ** 2 * K / (2 * theta * math.log(2) * math.expm1(lam))
                for n in range(K):
                    beta = 0.0
                    for m in range(u):
                        r = (n + m * S) % K
                        dF = (2 * F[0] if r == K - 1 else F[r + 1]) - F[r]
                        beta += math.exp(m * lam / K) * 2.0 ** (-r / K) * dF
                    D = Fraction(Yx(n + 1) - Yx(n), sh.c)
                    E = Fraction(Yx(n + 2) - 2 * Yx(n + 1) + Yx(n), sh.c)
                    pred = (theta - 1) * float(D) + theta / 3 * 2.0 ** (n / K) * beta
                    worst = max(worst, abs(pred - float(E)) / (1 + abs(float(E))))
                    if beta > -bstar and E <= 0:
                        viol += 1
        print(K, S, "u", u, "v", v, "identity (1) exact on all ranks;", "Lambda>0: max rel err of (2) %.2e, criterion violations %d" % (worst, viol) if sh.lam > 0 else "Lambda<0")
    print("rank-step identities checked:", checked)


if __name__ == "__main__":
    main()
