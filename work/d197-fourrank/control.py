"""World-transfer control for the block-synchronised four-rank code (stdlib, exact integers).

In the world 3x+c with c = 2^S - 3^K every admissible two-level word is an integer cycle, so every
object of the argument exists there.  For random admissible words on several shapes (K, S) this
checks, for every block end point j in [0, M) and W blocks back:
  A. the return lemma: the block ending at j has 7 dates iff j >= M - rho, the previous end point is
     (j + rho) mod M, clocks are 1,2,1,2,2 / 1,2,1,2,1,2,2, the last date is a mark;
  B. on windows avoiding the ranks K-7..K-1: every block word lies in the superset of fibers.py,
     c*C_r(w) = 2^(B_l) V_r(end) mod 3^l, and V_r(start) = (2^(B_l) V_r(end) - c*C_r(w))/3^l exactly;
  C. the letters and clocks give D_j modulo 3^N (N = number of dates in the window);
Broken inputs (must fail): the block rule 'j < rho' in place of 'j >= M - rho'; the weight 6 in place
of 7 in V_7.  In this world D_0 is about c times larger, so the count itself says nothing there.
`python3 -I control.py`  (about 20 s).
"""
from __future__ import annotations

import math
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fibers  # noqa: E402

FIB = {}
for _l in (5, 7):
    _c, _n = fibers.by_units(_l)
    FIB[_l] = _c


def make_cycle(K: int, S: int, rng: random.Random):
    """A random admissible two-level word and its integer cycle in the world 3x + c."""
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    while True:
        h = [rng.randint(0, 1)]
        for i in range(K - 1):
            h.append(rng.randint(0, h[i]) if b[i] == 1 else rng.randint(0, 1))
        if b[K - 1] == 2 or h[0] <= h[K - 1]:
            break
    e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
    assert min(e) >= 1 and sum(e) == S
    c = 2**S - 3**K
    x0 = 0
    acc = 0
    for t in range(K):
        x0 += 3 ** (K - 1 - t) * 2**acc
        acc += e[t]
    x = [x0]
    for i in range(K - 1):
        num = 3 * x[i] + c
        assert num % 2 ** e[i] == 0
        x.append(num >> e[i])
    assert (3 * x[K - 1] + c) == x[0] << e[K - 1]
    F = [0] * K
    Y = [0] * K
    for i in range(K):
        j = i * S % K
        F[j] = 2 ** (1 - h[i])
        Y[j] = F[j] * x[i]
    return c, F, Y


def run(K: int, S: int, W: int, seed: int, broken: str = "") -> dict:
    assert math.gcd(K, S) == 1 and 11 * K < 7 * S and 5 * S < 8 * K
    rng = random.Random(seed)
    c, F, Y = make_cycle(K, S, rng)
    ext = lambda A, n: A[n % K] << (n // K)  # noqa: E731  A(n+K) = 2 A(n)
    for n in range(2 * K):
        assert ext(Y, n + S) == 3 * ext(Y, n) + c * ext(F, n)
    dl = 2 * K - S          # T u = u - dl mod K, clock 2 iff u >= dl
    M = 2 * S - 3 * K
    rho = 8 * K - 5 * S
    clock = lambda u: 1 + (u >= dl)  # noqa: E731
    Tinv = lambda u: (u + dl) % K    # noqa: E731
    D = lambda u: ext(Y, u + 1) - ext(Y, u)  # noqa: E731
    wt = {3: 3, 7: 6 if broken == "weight" else 7}
    V = lambda r, u: ext(Y, u + r) - ext(Y, u) - wt[r] * D(u)  # noqa: E731
    cinv = {l: pow(c, -1, 3**l) for l in (5, 7)}
    stats = Counter()
    hist_seen = set()
    for j in range(M):
        # A: walk W blocks back from j
        u = j
        good = j <= K - 8
        blocks = []
        jj = j
        for s in range(W):
            l = 7 if (jj < rho if broken == "rule" else jj >= M - rho) else 5
            dates = []
            for _ in range(l):
                u = Tinv(u)
                dates.append(u)
            dates.reverse()                      # time order
            assert [clock(d) for d in dates] == fibers.CLOCKS[l]
            assert dl <= dates[-1] < K - dl       # last date is a mark
            assert (dates[-1] - dl) % K == jj     # T(mark) = end point
            blocks.append((l, dates, jj))
            good = good and max(dates) <= K - 8
            jj = (jj + rho) % M
            assert Tinv(dates[0]) - dl == jj          # previous mark gives the previous end point
            u = dates[0]
        stats["windows"] += 1
        if not good:
            stats["bad"] += 1
            continue
        hist = tuple(bl[0] for bl in blocks)
        hist_seen.add(hist)
        N = sum(hist)
        # B, C
        for s, (l, dates, end) in enumerate(blocks):
            word = tuple((F[d + 1] - F[d], F[d + 3] - F[d], F[d + 7] - F[d]) for d in dates)
            key3 = key7 = 0
            bsum = 0
            ex3 = ex7 = 0
            for i, (x1, x3, x7) in enumerate(word):
                w = 3 ** (l - 1 - i) * 2**bsum
                ex3 += w * (x3 - 3 * x1)
                ex7 += w * (x7 - 7 * x1)
                bsum += fibers.CLOCKS[l][i]
            mod = 3**l
            key3, key7 = ex3 % mod, ex7 % mod
            m = FIB[l].get(key3 * mod + key7, 0)
            assert m >= 1, "word outside the superset"
            for r, ex in ((3, ex3), (7, ex7)):
                assert (c * ex - 2**bsum * V(r, end)) % mod == 0
                assert 2**bsum * V(r, end) - c * ex == mod * V(r, dates[0])
            assert (cinv[l] * 2**bsum * V(3, end)) % mod == key3
        # C: D_j from letters and clocks
        # direct check of the linear relation over the whole window
        seq = [d for (l, dates, end) in reversed(blocks) for d in dates]   # time order
        acc = D(seq[0])
        for d in seq:
            acc = 3 * acc + c * (F[d + 1] - F[d]) * 1
            assert acc % (2 ** clock(d)) == 0
            acc >>= clock(d)
        assert acc == D(j)
        # the same relation read modulo 3^N: D_j is fixed by the letters and clocks alone
        resid = 0
        for d in seq:
            resid = (3 * resid + c * (F[d + 1] - F[d])) * pow(2, -clock(d), 3**N) % 3**N
        assert resid == D(j) % 3**N
        stats["good"] += 1
    # what the count would need in this world: 3^N >= max |D_j|, against the M blocks of one lap
    dmax = max(abs(D(j)) for j in range(K))
    n_need = 0
    while 3**n_need < dmax:
        n_need += 1
    return {"K": K, "S": S, "M": M, "rho": rho, "W": W, "windows": stats["windows"], "good": stats["good"],
            "bad": stats["bad"], "histories": len(hist_seen), "ok": len(hist_seen) <= W + 1,
            "dates needed for 3^N >= max|D|": n_need, "dates in one lap": K}


def main() -> None:
    for (K, S, W) in ((306, 485, 3), (971, 1539, 4), (971, 1539, 6), (2248, 3563, 5), (15601, 24727, 8)):
        for seed in (1, 2):
            print(run(K, S, W, seed))
    for broken in ("rule", "weight"):
        try:
            run(971, 1539, 4, 1, broken)
            print("broken input", broken, "NOT rejected")
        except AssertionError as exc:
            print("broken input", broken, "rejected:", exc or "assertion")


if __name__ == "__main__":
    main()
