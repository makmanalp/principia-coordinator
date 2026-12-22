"""Pandoro328: world control for alfredrossi part 14 (n-efa965fbf2).

In 3x+d with d = 2^S - 3^K every two-level word t_i in {a_i, a_i - 1} (strictly increasing over the lap)
is a real integer cycle of T_d(x) = x/2, (3x+d)/2.  The part-14 pipeline, transported to world d
(recurrence 2^b D_{j+1} = 3 D_j + d*eta_j; bounds scaled by d), must NOT exclude these cycles:
for every word and every consecutive rank pair, the true D_0 must pass the past test, the future
test, and lie inside the size interval.  A mutated pipeline (rounding with d replaced by 1) must
reject them.
Usage: python3 -I control.py [S K LP LF [NSAMPLE]]   (default 27 17 2 2, exhaustive)
"""

import math
import random
import sys
from itertools import product


def words_of(S: int, K: int, nsample: int):
    """All two-level words for small K; else nsample random ones (collisions repaired left to right)."""
    a = lambda j: (j * S) // K  # noqa: E731
    if nsample == 0:
        yield from product((0, 1), repeat=K)
        return
    rng = random.Random(328)
    for _ in range(nsample):
        e = [rng.randrange(2) for _ in range(K)]
        for i in range(K - 1):
            if a(i + 1) - a(i) == 1 and e[i] == 0 and e[i + 1] == 1:
                e[i + 1] = 0
        if a(K) - a(K - 1) == 1 and e[K - 1] == 0 and e[0] == 1:
            e[0] = 0  # wrap-around (t_K = t_0 + S)
            for i in range(K - 1):  # re-repair after the change
                if a(i + 1) - a(i) == 1 and e[i] == 0 and e[i + 1] == 1:
                    e[i + 1] = 0
        yield tuple(e)


def run(S: int, K: int, LP: int, LF: int, nsample: int = 0) -> None:
    d = 2**S - 3**K
    assert d > 0 and d % 2 and d % 3
    a = lambda j: (j * S) // K  # noqa: E731
    q = pow(S, -1, K)
    p = (q * S - 1) // K
    H = LP + LF
    R = min(min(h * S % K, (-h * S) % K) for h in range(1, H + 1))
    print(f"world 3x+{d}  (S,K)=({S},{K})  q={q} p={p}  J=[-{LP},{LF}]  R={R}")
    assert R >= 2
    B = {j: a(j + 1) - a(j) for j in range(-LP - 1, LF + 1)}

    def back(n: int, lo: int, hi: int, dd: int) -> int | None:
        last = 0
        for j in range(hi - 1, lo - 1, -1):
            u = n << B[j]
            eta = next(e for e in (-1, 0, 1) if (u - dd * e) % 3 == 0)
            if B[j] == 1 and eta * last == -1:
                return None
            n, last = (u - dd * eta) // 3, eta
        return n

    aF = a(LF)
    F = {back(n, 0, LF, d) % (1 << aF) for n in range(3**LF) if back(n, 0, LF, d) is not None}
    Fbad = {back(n, 0, LF, 1) % (1 << aF) for n in range(3**LF) if back(n, 0, LF, 1) is not None}
    # size interval, same estimates as part 14 sec. 2, times d
    Lam = S * math.log(2) - K * math.log(3)
    z = (math.log(2) - q * Lam) / K
    A = math.expm1(z) / math.expm1(Lam)
    low = d * LP * (A + math.exp(z)) / 6
    up = d * 2 * math.exp(Lam) * ((A + math.exp(z)) * 2 ** (R / K) * (3 * K + 1) / 4 - math.exp(z) * (K - q) / 2) / 3
    print(f"  size interval ({low:.1f}, {up:.1f})  |F|={len(F)} of {2**aF}")
    words = ok = bad_rejected = checks = 0
    for e in words_of(S, K, nsample):
        t = [a(i) - e[i] for i in range(K)]
        tt = t + [t[0] + S]
        if any(tt[i + 1] <= tt[i] for i in range(K)):
            continue
        words += 1
        x0 = sum(3 ** (K - 1 - j) * 2 ** (t[j] - t[0]) for j in range(K))
        xs = [x0]
        for i in range(1, 3 * K):
            gap = (t[i % K] + S * (i // K)) - (t[(i - 1) % K] + S * ((i - 1) // K))
            num = 3 * xs[-1] + d
            assert num % (1 << gap) == 0
            xs.append(num >> gap)
        assert xs[K] == x0 and all(x % 2 for x in xs)

        def Y(i: int) -> int:
            ii = i % K
            ti = t[ii] + S * (i // K)
            return xs[ii] * 2 ** (1 + ti - a(i))

        for r in range(R - 1):
            i = r * q % K
            i2 = i + q
            assert all(a(i2 + j) - a(i + j) == p for j in range(-LP, LF + 1))
            D = {j: Y(i2 + j + K) - Y(i + j + K) for j in range(-LP, LF + 1)}
            for j in range(-LP, LF):
                eta = (2 ** B[j] * D[j + 1] - 3 * D[j]) // d
                assert 2 ** B[j] * D[j + 1] == 3 * D[j] + d * eta and eta in (-1, 0, 1)
            D0 = D[0]
            checks += 1
            good = (
                back(D[LF], 0, LF, d) == D0
                and D0 % (1 << aF) in F
                and back(D0, -LP, 0, d) is not None
                and low < D0 < up
            )
            ok += good
            mutated = D0 % (1 << aF) in Fbad and back(D0, -LP, 0, 1) is not None and back(D[LF], 0, LF, 1) == D0
            bad_rejected += not mutated
    print(f"  words {words}  pairs checked {checks}  true D_0 passing all four tests {ok}")
    print(f"  mutated pipeline (d->1 in rounding) rejects {bad_rejected} of {checks}")


if __name__ == "__main__":
    args = [int(v) for v in sys.argv[1:]] or [27, 17, 2, 2]
    run(*args)
