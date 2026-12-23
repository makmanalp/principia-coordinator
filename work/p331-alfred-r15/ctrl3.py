"""Pandoro331: three-level world control for alfredrossi part 15 (n-26469ac780).

In 3x+d with d = 2^S - 3^K every word h_i in {0,1,2} with t_i = a_i - h_i strictly increasing over the lap
(h_{j+1}-h_j < b_j, wrap included) is a real integer cycle of x -> x/2, (3x+d)/2.  The part-15 pipeline
transported to world d: for ranks r, r+k (r+k<R) and a level l whose indicator lists agree on
J=[-LP-1, LF], D_j = Y_{i+kq+j} - Y_{i+j} (Y = 2^{2-h} x) must be divisible by c_l on [-LP, LF], the
scaled eta' must lie in {0,+-1}, and D' = D/c_l must pass back-rounding, the future test, the past
test (collision rule) and the size interval (k*low/c, k*up/c) with low = d*N*A/6 (N = #marks with h<=2
= K here), up = d*4e^Lam/3*((A+e^z)2^{R/K}(K/(2 ln 2)+1) - e^z(K-q)/2).  Also 3*D_0 is compared with
the positive formula d*sum W_j e^{j Lam/K} F_{i+j} (A + e^z [j<q]) for adjacent ranks.
Mutants: (M1) lists disagree but we divide anyway; (M2) wrong c (c_1 := 2); both must reject.
Usage: python3 -I ctrl3.py S K LP LF [NSAMPLE]   (NSAMPLE=0: all words; else sampled with planted agreement)
"""

import math
import random
import sys
from collections import Counter
from collections.abc import Iterator

FV = {0: 4, 1: 2, 2: 1}
CL = {0: 1, 1: 3, 2: 2}


def all_words(K: int, b: list[int]) -> Iterator[tuple[int, ...]]:
    def rec(pre: list[int]) -> Iterator[tuple[int, ...]]:
        j = len(pre)
        if j == K:
            if pre[0] - pre[-1] < b[K - 1]:
                yield tuple(pre)
            return
        for h in range(3):
            if j == 0 or h - pre[-1] < b[j - 1]:
                pre.append(h)
                yield from rec(pre)
                pre.pop()

    yield from rec([])


def sample_words(K: int, b: list[int], R: int, q: int, LP: int, LF: int, n: int) -> Iterator[tuple[int, ...]]:
    """Random words; with prob 1/2 a level-l pattern is planted on all R windows (other levels random)."""
    rng = random.Random(331)
    W = LP + 1 + LF + 1
    cent = [r * q % K for r in range(R)]
    for it in range(n):
        while True:
            fixed: dict[int, tuple[int, ...]] = {}
            lv = it % 3
            pat = [rng.random() < 0.4 for _ in range(W)]
            for c0 in cent:
                for j in range(W):
                    fixed[(c0 - LP - 1 + j) % K] = (lv,) if pat[j] else tuple(x for x in range(3) if x != lv)
            h = sample_fill(K, b, fixed, rng)
            if h is not None:
                yield h
                break


def sample_fill(K: int, b: list[int], allowed: dict[int, tuple[int, ...]], rng: random.Random) -> tuple[int, ...] | None:
    """Sequential sampling with feasibility: lower bounds L_j propagated backwards around the circle twice."""
    al = [allowed.get(i, (0, 1, 2)) for i in range(K)]
    lo = [min(a) for a in al]
    for _ in range(2):
        for j in range(K - 1, -1, -1):  # h_j >= h_{j+1} - b_j + 1
            lo[j] = max(lo[j], lo[(j + 1) % K] - b[j] + 1)
            lo[j] = min((x for x in al[j] if x >= lo[j]), default=9)
    if max(lo) > 2:
        return None
    h: list[int] = []
    for j in range(K):
        up = 2 if j == 0 else h[-1] + b[j - 1] - 1
        ch = [x for x in al[j] if lo[j] <= x <= up]
        if not ch:
            return None
        h.append(rng.choice(ch))
    if h[0] - h[-1] >= b[K - 1]:
        return None
    return tuple(h)


def run(S: int, K: int, LP: int, LF: int, nsample: int = 0) -> None:
    d = 2**S - 3**K
    assert d > 0 and d % 2 and d % 3

    def a(j: int) -> int:
        return (j * S) // K

    q = pow(S, -1, K)
    p = (q * S - 1) // K
    H = LP + 1 + LF
    R = min(min(h * S % K, (-h * S) % K) for h in range(1, H + 1))
    b = [a(j + 1) - a(j) for j in range(K)]
    B = {j: a(j + 1) - a(j) for j in range(-LP - 2, LF + 2)}
    print(f"world 3x+{d}  (S,K)=({S},{K})  q={q} p={p}  Jext=[-{LP + 1},{LF}]  R={R}")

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
    Fset = {v % (1 << aF) for n in range(3**LF) if (v := back(n, 0, LF, d)) is not None}
    Lam = S * math.log(2) - K * math.log(3)
    z = (math.log(2) - q * Lam) / K
    A = math.expm1(z) / math.expm1(Lam)
    ez = math.exp(z)
    low1 = d * K * A / 6
    up1 = d * 4 * math.exp(Lam) / 3 * ((A + ez) * 2 ** (R / K) * (K / (2 * math.log(2)) + 1) - ez * (K - q) / 2)
    print(f"  adjacent size interval ({low1:.4g}, {up1:.4g})  A={A:.4f}  |F|={len(Fset)} of {2**aF}")
    st: Counter[str] = Counter()
    maxrel = 0.0
    words = all_words(K, b) if nsample == 0 else sample_words(K, b, R, q, LP, LF, nsample)
    for h in words:
        t = [a(i) - h[i] for i in range(K)]
        tt = t + [t[0] + S]
        assert all(tt[i + 1] > tt[i] for i in range(K))
        st["words"] += 1
        x0 = sum(3 ** (K - 1 - j) * 2 ** (t[j] - t[0]) for j in range(K))
        xs = [x0]
        for i in range(1, K + 1):
            gap = tt[i] - tt[i - 1] if i < K else tt[K] - tt[K - 1]
            num = 3 * xs[-1] + d
            assert num % (1 << gap) == 0
            xs.append(num >> gap)
        assert xs[K] == x0

        def Y(i: int) -> int:
            ii = i % K
            ti = t[ii] + S * (i // K)
            return xs[ii] * 2 ** (2 + ti - a(i))

        for r in range(R - 1):
            i = r * q % K + K
            # positive formula check, adjacent ranks
            D0 = Y(i + q) - Y(i)
            th = lambda m: (m * S % K) / K  # noqa: E731
            rhs = d * sum(
                2 ** (th(i) - th(i + j)) * math.exp(j * Lam / K) * FV[h[(i + j) % K]] * (A + (ez if j < q else 0))
                for j in range(K)
            )
            maxrel = max(maxrel, abs(rhs - 3 * D0) / (3 * D0))
            for k in range(1, R - r):
                i2 = i + k * q
                assert all(a(i2 + j) - a(i + j) == k * p for j in range(-LP - 1, LF + 1))
                D = {j: Y(i2 + j) - Y(i + j) for j in range(-LP - 1, LF + 1)}
                for lv in range(3):
                    same = all((h[(i + j) % K] == lv) == (h[(i2 + j) % K] == lv) for j in range(-LP - 1, LF + 1))
                    for cc, tag in ((CL[lv], "agree" if same else "M1"), (2, "M2") if lv == 1 and same else (0, "")):
                        if not cc:
                            continue
                        st[tag + "_pairs"] += 1
                        ok = all(D[j] % cc == 0 for j in range(-LP, LF + 1))
                        if ok:
                            Dp = {j: D[j] // cc for j in range(-LP, LF + 1)}
                            for j in range(-LP, LF):
                                e2 = 2 ** B[j] * Dp[j + 1] - 3 * Dp[j]
                                ok = ok and e2 % d == 0 and e2 // d in (-1, 0, 1)
                            ok = (
                                ok
                                and back(Dp[LF], 0, LF, d) == Dp[0]
                                and Dp[0] % (1 << aF) in Fset
                                and back(Dp[0], -LP, 0, d) is not None
                                and k * low1 / cc < Dp[0] < k * up1 / cc
                            )
                        st[tag + "_pass"] += ok
                        if tag == "agree" and not ok:
                            print("  FAIL (real cycle excluded):", h, r, k, lv)
    print(f"  max rel err positive formula vs 3D_0: {maxrel:.2e}")
    for kk in ("words", "agree_pairs", "agree_pass", "M1_pairs", "M1_pass", "M2_pairs", "M2_pass"):
        print(f"  {kk} {st[kk]}")


if __name__ == "__main__":
    args = [int(v) for v in sys.argv[1:]] or [27, 17, 2, 2]
    run(*args)
