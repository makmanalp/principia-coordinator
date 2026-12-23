"""Delayed-jump Beatty family D(a,c,K,S), a <= 1/2: each Beatty jump of delta_j = max(0, floor(a j - c))
is kept or delayed by one odd step, independently. Sample members, compute G(w) and the first run r.
A member survives (W) at d = 1 whenever G(w) < log2(y_0) + lam, and y_0 >= F = (3^K - 2^K)/Delta.
Pandoro356."""

from __future__ import annotations

import math
import random
import sys

sys.path.insert(0, "<repo>/work/p356-repetitive")
from rep import G_of, LOG3, word_from_gaps  # noqa: E402


def jumps(a: float, c: float, K: int) -> list[int]:
    """Odd-step indices j (1 <= j <= K-1) where delta_j - delta_{j-1} = 1 for the Beatty delta."""
    dl = [max(0, math.floor(a * j - c)) for j in range(K)]
    return [j for j in range(1, K) if dl[j] - dl[j - 1] == 1]


def member(a: float, c: float, K: int, S: int, bits: list[int]) -> list[int]:
    J = [j for j in jumps(a, c, K) if j <= K - 2]  # delayable inside the word
    times = set(j + b for j, b in zip(J, bits))
    dl, cur = [], 0
    for j in range(K):
        if j in times or (j == K - 1 and False):
            cur += 1
        dl.append(cur)
    s = [j + dl[j] for j in range(K)]
    e = [s[j + 1] - s[j] for j in range(K - 1)] + [S - s[K - 1]]
    assert all(x in (1, 2) for x in e[:-1]) and e[-1] >= 2
    return word_from_gaps(e)


def n_bits(a: float, c: float, K: int) -> int:
    return len([j for j in jumps(a, c, K) if j <= K - 2])


def run(a_frac: float, c: float, K: int, N: int, seed: int = 1) -> None:
    a = a_frac * (LOG3 - 1)
    assert a <= 0.5
    S = math.ceil(K * LOG3)
    while 2**S <= 3**K:
        S += 1
    nb = n_bits(a, c, K)
    rng = random.Random(seed)
    Gs, r0 = [], None
    for _ in range(N):
        v = member(a, c, K, S, [rng.randrange(2) for _ in range(nb)])
        r = v.index(0) - 1  # number of leading gap-1 odd steps = leading ones minus... (ones before first 0) - 1
        G, wit = G_of(v)
        Gs.append(G)
        r0 = r
    Gs.sort()
    print(f"a={a_frac}k={a:.4f} c={c} K={K} S={S} free bits={nb} first-run r={r0} (c/a={c / a:.1f}) "
          f"G: min {Gs[0]:.2f} median {Gs[len(Gs) // 2]:.2f} max {Gs[-1]:.2f}  G-r max {Gs[-1] - r0:.2f}")


if __name__ == "__main__":
    for a_frac, c, K, N in [(0.3, 4, 600, 200), (0.5, 6, 600, 200), (0.8, 8, 600, 200), (0.85, 3, 600, 200),
                            (0.5, 6, 3000, 40), (0.8, 8, 3000, 40), (0.85, 20, 3000, 40)]:
        run(a_frac, c, K, N)
