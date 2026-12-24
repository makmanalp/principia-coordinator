"""Two-level clock words at a fixed shape (S,K): convexity of the rational cycle, J of n-a7c37eea63 (2).

Each two-level word h (h_0 = 0, e_i = b_i + h_i - h_{i+1} >= 1) is the clock of a genuine 3x+c cycle with
c = 2^S - 3^K and x_0 = sum_k 3^(K-1-k) 2^(t_k); convexity E >= 0 is scale-free, so it is a property of the word.
Stdlib only. Usage: python3 -I words.py S K TRIES SEED [JMAX]
"""

from __future__ import annotations

import math
import random
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from census import J_bounds  # noqa: E402


def word_cycle(h: list[int], S: int, K: int) -> tuple[list[int], list[int], int] | None:
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
    if min(e) < 1:
        return None
    t = [0]
    for x in e[:-1]:
        t.append(t[-1] + x)
    c = 2**S - 3**K
    x0 = sum(3 ** (K - 1 - k) * 2 ** t[k] for k in range(K))
    xs = [x0]
    for i in range(K - 1):
        y = 3 * xs[-1] + c
        assert y % 2 ** e[i] == 0
        xs.append(y >> e[i])
    assert (3 * xs[-1] + c) >> e[-1] == x0
    return xs, t, c


def convexity(h: list[int], xs: list[int], S: int, K: int) -> tuple[int, int]:
    rank = [(i * S) % K for i in range(K)]
    Y = [0] * K
    for i in range(K):
        Y[rank[i]] = 2 ** (1 - h[i]) * xs[i]
    Yx = Y + [2 * Y[0], 2 * Y[1]]
    D = [Yx[j + 1] - Yx[j] for j in range(K + 1)]
    E = [D[j + 1] - D[j] for j in range(K)]
    return sum(1 for v in E if v < 0), sum(1 for v in D[:K] if v <= 0)


def random_word(S: int, K: int, p: float, rng: random.Random) -> list[int]:
    b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
    while True:
        h = [0]
        for i in range(K - 1):
            if b[i] == 1 and h[-1] == 0:
                h.append(0)
            else:
                h.append(1 if rng.random() < p else 0)
        if b[K - 1] + h[K - 1] - h[0] >= 1 and sum(h) > 0:
            return h


def main() -> None:
    S, K, tries, seed = (int(a) for a in sys.argv[1:5])
    jmax = int(sys.argv[5]) if len(sys.argv) > 5 else 400
    rng = random.Random(seed)
    lam = S * math.log(2) - K * math.log(3)
    print(f"shape S={S} K={K} KLambda={K * lam:.6g} log_K(1/Lambda)={math.log(1 / lam) / math.log(K):.3f}")
    stats = {"conv": 0, "all": 0}
    shown = 0
    for k in range(tries):
        p = rng.choice([0.05, 0.1, 0.2, 0.3, 0.5, 0.7])
        h = random_word(S, K, p, rng)
        wc = word_cycle(h, S, K)
        if wc is None:
            continue
        xs, t, c = wc
        negE, negD = convexity(h, xs, S, K)
        stats["all"] += 1
        conv = negE == 0 and negD == 0
        stats["conv"] += conv
        if conv:
            stats.setdefault("ones", []).append(sum(h))
        if conv and (shown < 4 or sum(h) > stats.get("best", 0)):
            stats["best"] = max(stats.get("best", 0), sum(h))
            shown += 1
            ranks1 = [(i * S) % K for i in range(K) if h[i] == 1]
            eta_num = K - max(ranks1)
            jb = -(-2 * K // eta_num)
            m = min(xs)
            jl, jg = J_bounds(t, K, S) if K <= jmax else (-1, -1)
            print(f"  convex word p={p}: ones={sum(h)} m/c={m / c:.4g} maxratio={max(xs) / m:.4f} "
                  f"eta={eta_num}/{K} Jband={jb} J_lo={jl} J_greedy={jg}", flush=True)
    print("convex/all", stats["conv"], stats["all"], "max ones among convex", max(stats.get("ones", [0])))


if __name__ == "__main__":
    main()
