"""The band family B(K, S, B) of two-level words and its checks (stdlib; python3 -I family.py ...).

Rule (dates in order, f_0 = 2, W = running sum of 2^(-rank_i/K) (f_i - 3/2), half-steps in [1/4, 1/2]):
  forced : f_(i-1) = 2 at a gap-1 date  ->  f_i = 2
  2 is allowed when W <= B - 1/2 (gap-2 date) or W <= B - 1 (gap-1 date: the next letter is forced up)
  1 is allowed when W >= -B + 1/2
  both allowed -> a free binary choice.
Claims checked here: every output is admissible, |W| <= B at every date (B >= 1), and every 6
consecutive dates hold a free choice, so the family has at least 2^floor((K-1)/6) words.

  python3 -I family.py exhaust K S B        every word of the family (small K): all three claims, plus
                                            the count and, for Lambda > 0, how many are convex
  python3 -I family.py sample K S B SEEDS   sampled words with the full exact certificate
"""

from __future__ import annotations

import math
import random
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from twolevel import Shape  # noqa: E402


def options(sh: Shape, i: int, prev: int, walk: float, band: float) -> list[int]:
    if sh.w[i - 1] == 1 and prev == 2:
        return [2]
    out = []
    if walk >= -band + 0.5:
        out.append(1)
    if walk <= band - (1.0 if sh.w[i] == 1 else 0.5):
        out.append(2)
    return out


def sample(sh: Shape, band: float, seed: int) -> tuple[list[int], int, int, float, float]:
    """One word; returns (f, free choices, longest run of dates without one, min W, max W)."""
    rng = random.Random(seed)
    K = sh.K
    f = [2] * K
    walk = 0.5
    lo, hi, free, gap, worst = 0.0, 0.5, 0, 0, 0
    for i in range(1, K):
        opts = options(sh, i, f[i - 1], walk, band)
        assert opts, "rule stuck"
        if len(opts) == 2:
            free += 1
            gap = 0
            v = opts[rng.getrandbits(1)]
        else:
            gap += 1
            worst = max(worst, gap)
            v = opts[0]
        f[i] = v
        walk += 2.0 ** (-sh.rank[i] / K) * (v - 1.5)
        lo, hi = min(lo, walk), max(hi, walk)
    return f, free, worst, lo, hi


def exhaust(sh: Shape, band: float) -> None:
    K = sh.K
    count = convex = 0
    min_free, worst_gap, worst_abs = K, 0, 0.0
    f = [2] * K
    # iterative depth-first walk over the choice tree
    stack: list[tuple[int, int, float, int, int, int, float]] = [(1, 2, 0.5, 0, 0, 0, 0.5)]
    while stack:
        i, v, walk, free, gap, worst, amax = stack.pop()
        f[i - 1] = v
        if i == K:
            assert sh.admissible(f), f
            count += 1
            min_free, worst_gap, worst_abs = min(min_free, free), max(worst_gap, worst), max(worst_abs, amax)
            if sh.lam > 0:
                cert = sh.certificate(f)
                assert all(cert[k][2] for k in "YDE")
                if cert["E"][1] == 0 and cert["E"][0] == 0:
                    convex += 1
            continue
        opts = options(sh, i, v, walk, band)
        assert opts, "rule stuck"
        for nv in opts:
            nw = walk + 2.0 ** (-sh.rank[i] / K) * (nv - 1.5)
            if len(opts) == 2:
                stack.append((i + 1, nv, nw, free + 1, 0, worst, max(amax, abs(nw))))
            else:
                stack.append((i + 1, nv, nw, free, gap + 1, max(worst, gap + 1), max(amax, abs(nw))))
    floor = (K - 1) // 6
    ok = min_free >= floor and worst_gap <= 5 and worst_abs <= band + 1e-12
    print(f"K={K} S={sh.S} B={band}: words={count} >= 2^{floor}={2**floor}; min free choices on a path={min_free};"
          f" longest run without a free choice={worst_gap}; max|W|={worst_abs:.3f};"
          + (f" convex (E>0 at every rank)={convex};" if sh.lam > 0 else "") + (" PASS" if ok and count >= 2**floor else " FAIL"))


if __name__ == "__main__":
    mode, K, S, band = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    sh = Shape(K, S)
    if mode == "exhaust":
        exhaust(sh, band)
    else:
        u, lam = sh.u, sh.lam
        theta = math.exp((math.log(2) - u * lam) / K)
        bstar = (theta - 1) ** 2 * K * math.exp(-lam) / (2 * theta * math.log(2) * math.expm1(lam)) if lam > 0 else float("nan")
        mult = (2 ** (1 / K) + 1) * (2 * math.exp(u * lam / K) - 1) if lam > 0 else float("nan")  # Abel summation
        n0 = math.ceil(math.log((2 / 3) * (math.log(2) + 1 / K) / abs(lam) + 1, 3))
        print(f"shape K={K} S={S} Lambda={lam:.4e} u={u} theta-1={theta - 1:.4e} beta*={bstar:.3f} n0={n0}"
              f" target P(n0) < {K / (n0 + 2):.0f}")
        print("seed free/K gap  minW maxW  bound=mult*(osc+|W_K|)  adm closed D<=0 E<0 E=0  switches/K  P(n0)/ends  sec")
        for seed in range(int(sys.argv[5])):
            t0 = time.time()
            f, free, worst, lo, hi = sample(sh, band, seed)
            wk = sum(2.0 ** (-sh.rank[i] / K) * (f[i] - 1.5) for i in range(K))
            cert = sh.certificate(f)
            p, ends = sh.window_count(f, n0)
            print(seed, f"{free / K:.3f}", worst, f"{lo:.2f} {hi:.2f}", f"{mult * (hi - lo + abs(wk)):.2f}",
                  sh.admissible(f), all(cert[k][2] for k in "YDE"), cert["D"][0] + cert["D"][1], cert["E"][1], cert["E"][0],
                  f"{sh.switches(f) / K:.4f}", f"{p}/{ends}", f"{time.time() - t0:.0f}", flush=True)
