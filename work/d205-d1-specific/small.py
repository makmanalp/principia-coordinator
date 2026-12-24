"""Small exact checks for the d = 1 candidate list (stdlib; python3 -I small.py).

(a) Norm test (candidate C3).  Rank order F(j), P(z) = sum_j F(j) z^(K-1-j).  With t = 3^u 2^(-v) mod c
    (uS = 1 + vK; t^K = 2, t^S = 3 mod c):  N(f) = t^((S-1)(K-1)) P(t) mod c, hence gcd(c, N(f)) divides
    Res(P, z^K - 2) = det(P(A)), A = companion matrix of z^K - 2.  Checked for every word in {1,2}^K.
    Also |Res| = 2^(K-1) prod_k |Fhat(k)| (floats) and Res != 0.
(b) Two-sum test (candidate C4).  Extended Y(n + K) = 2 Y(n), Z(n) = Y(n+a) + Y(n+b) - Y(n+c) - Y(n+d).
    In world c (3 does not divide c): Z(n) = 0 at one rank forces Z = 0 at the previous date unless the
    forcing psi = +-3c there (a stencil that straddles the seam).  Search admissible words for stencils
    with Z(n) = 0 at some but not all ranks, and report where the zero dies.
(c) Seam run (the number of cuts for which the word stays two-level) of the ten witness words.
"""
from __future__ import annotations

import cmath
import itertools
import math
import sys

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/d190-convergent")
import family  # noqa: E402
from twolevel import Shape  # noqa: E402


def det_bareiss(m: list[list[int]]) -> int:
    n = len(m)
    m = [r[:] for r in m]
    sign, prev = 1, 1
    for k in range(n - 1):
        if m[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if m[i][k]), None)
            if sw is None:
                return 0
            m[k], m[sw] = m[sw], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[-1][-1]


def norm_of(F: list[int]) -> int:
    """det of multiplication by P(alpha) on Z[alpha], alpha^K = 2, P = sum F(j) alpha^(K-1-j)."""
    K = len(F)
    coef = [F[K - 1 - e] for e in range(K)]  # coefficient of alpha^e
    rows = []
    for i in range(K):  # alpha^i * P
        r = [0] * K
        for e in range(K):
            if i + e < K:
                r[i + e] += coef[e]
            else:
                r[i + e - K] += 2 * coef[e]
        rows.append(r)
    return det_bareiss(rows)


def part_a() -> None:
    print("(a) norm test")
    for K, S in ((5, 8), (7, 11), (7, 12), (8, 13), (9, 14), (11, 17), (12, 19)):
        sh = Shape(K, S)
        c = abs(sh.c)
        v = (sh.u * S - 1) // K
        t = pow(3, sh.u, c) * pow(pow(2, v, c), -1, c) % c if c > 1 else 0
        assert c == 1 or (pow(t, K, c) == 2 % c and pow(t, S, c) == 3 % c)
        words = cyc = 0
        worst = 0.0
        for f in itertools.product((1, 2), repeat=K):
            fl = list(f)
            F = sh.by_rank(fl)
            N = sh.horner(fl)
            res = norm_of(F)
            assert res != 0
            if c > 1:
                pt = sum(F[j] * pow(t, K - 1 - j, c) for j in range(K)) % c
                assert N % c == pow(t, (S - 1) * (K - 1), c) * pt % c, (K, S, f)
            g = math.gcd(c, N)
            assert res % g == 0, (K, S, f, g, res)
            prod = 1.0
            for k in range(K):
                prod *= abs(sum(F[j] * 2.0 ** (-j / K) * cmath.exp(-2j * math.pi * j * k / K) for j in range(K)))
            worst = max(worst, abs(abs(res) / (2.0 ** (K - 1) * prod) - 1))
            words += 1
            cyc += g == c
        print(f"  ({K},{S}) c={sh.c}: {words} words, identity and gcd(c,N) | Res hold for all; words with c | N(f): {cyc};"
              f" max rel. error of |Res| = 2^(K-1) prod|Fhat|: {worst:.1e}")


def part_b() -> None:
    print("(b) two-sum zeros in world c")
    for K, S in ((12, 19), (17, 27), (19, 30)):
        sh = Shape(K, S)
        c = sh.c
        assert c % 3 != 0
        found = 0
        shown = 0
        total = 0
        import random
        rng = random.Random(1)
        cand = []
        if K <= 12:
            cand = [list(f) for f in itertools.product((1, 2), repeat=K)]
        else:
            cand = [[rng.choice((1, 2)) for _ in range(K)] for _ in range(3000)]
        for f in cand:
            if not sh.admissible(f):
                continue
            total += 1
            # exact rank values of the world-c cycle
            Y = [0] * K
            v = sh.horner(f)
            for i in range(K):
                Y[sh.rank[i]] = v
                tt = 3 * v + c * f[i]
                assert tt % (1 << sh.w[i]) == 0
                v = tt >> sh.w[i]
            assert v == Y[0]
            F = sh.by_rank(f)
            ext = lambda n: Y[n % K] << (n // K)  # noqa: E731
            extF = lambda n: F[n % K] << (n // K)  # noqa: E731
            hit = False
            for a, b, cc, d in itertools.product(range(K), repeat=4):
                if not (a <= b and cc <= d and a < cc) or {a, b} == {cc, d}:
                    continue
                Z = [ext(n + a) + ext(n + b) - ext(n + cc) - ext(n + d) for n in range(K)]
                z = [n for n in range(K) if Z[n] == 0]
                if z and len(z) < K:
                    hit = True
                    if shown < 3:
                        n = z[0]
                        # previous date: rank m with m + S = n (mod K)
                        m = (n - S) % K
                        psi = extF(m + a) + extF(m + b) - extF(m + cc) - extF(m + d)
                        Zm = ext(m + a) + ext(m + b) - ext(m + cc) - ext(m + d)
                        print(f"  ({K},{S}) word {''.join(map(str, f))} stencil +{a} +{b} -{cc} -{d}: Z = 0 at ranks {z};"
                              f" one date earlier (rank {m}): Z/c = {Zm / c:+.0f}, psi = {psi:+d}, 3Z + c psi = {3 * Zm + c * psi}")
                        shown += 1
                    break
            found += hit
        print(f"  ({K},{S}): {found} of {total} admissible words have a stencil with a two-sum zero at some but not all ranks")


def part_c() -> None:
    print("(c) seam runs of the witness words at (190537, 301994)")
    sh = Shape(190537, 301994)
    K = sh.K
    words = []
    for band in (1.0, 4.0):
        for seed in (0, 1):
            words.append((f"family B={band:g} seed {seed}", family.sample(sh, band, seed)[0]))
    for band in (1.0, 3.0, 6.0):
        for seed in (0, 1):
            words.append((f"steered band {band:g} seed {seed}", sh.greedy_word(seed, band)))
    for name, f in words:
        F = sh.by_rank(f)
        bottom = next(j for j in range(K) if F[j] != 1)
        top = next(j for j in range(K) if F[K - 1 - j] != 2)
        runs = 1 + sum(1 for j in range(K - 1) if F[j] != F[j + 1])
        print(f"  {name}: bottom run of F=1: {bottom}, top run of F=2: {top}, cuts N = {1 + bottom + top}; mean rank run {K / runs:.2f}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
