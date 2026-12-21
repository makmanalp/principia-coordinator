"""erichou's carry charge (n-890ae50f28) in the planted-5 world, stdlib.

f(y) = 1 iff the shortcut orbit T(2u) = u, T(2u+1) = 3u+2 of y reaches 1 before the
planted terminal 5 (no cap). R(j, s) = Pr[f(y) = 0, f(3^s y - 1) = 1] for y uniform in
[2^j, 2^(j+1)): exhaustive for j <= JEX, else SAMPLES uniform draws (seeded).
Q_K = sqrt(K)/(s K) sum_{j = K//2}^{K} R(j, s), s = floor(K^(1/3)).
In true 3x+1 (no plant) f = 1 on the verified range, so R = 0 there.

Run: python3 ec.py > data/ec_planted5.txt
"""

from __future__ import annotations

import math
import random

JEX, JMAX, SAMPLES = 20, 40, 20000
memo: dict[int, int] = {1: 1, 5: 0}


def f(y: int) -> int:
    path: list[int] = []
    while y not in memo:
        path.append(y)
        y = 3 * (y >> 1) + 2 if y & 1 else y >> 1
    v = memo[y]
    for z in path:
        if z < 1 << 22:
            memo[z] = v
    return v


def rate(j: int, s: int, rng: random.Random) -> tuple[float, float]:
    """R(j, s) and Pr[f(y) = 0] on octave j."""
    m = 3**s
    if j <= JEX:
        ys: range | list[int] = range(1 << j, 1 << (j + 1))
    else:
        ys = [rng.randrange(1 << j, 1 << (j + 1)) for _ in range(SAMPLES)]
    hit = zero = 0
    for y in ys:
        if f(y) == 0:
            zero += 1
            hit += f(m * y - 1)
    return hit / len(ys), zero / len(ys)


def main() -> None:
    rng = random.Random(20261221)
    tab: dict[tuple[int, int], float] = {}
    print(
        "j  s  R(j,s)   Pr[f=0]   (exhaustive j <= %d, else %d samples)"
        % (JEX, SAMPLES)
    )
    for j in range(4, JMAX + 1):
        for s in (2, 3):
            r, z = rate(j, s, rng)
            tab[j, s] = r
            print(f"{j:2d} {s} {r:.4f} {z:.4f}", flush=True)
    print("\nK  s  Q_K")
    for k in range(8, JMAX + 1):
        s = int(round(k ** (1 / 3) * 1e9)) // 10**9
        q = math.sqrt(k) / (s * k) * sum(tab[j, s] for j in range(k // 2, k + 1))
        print(f"{k:2d} {s} {q:.4f}")


if __name__ == "__main__":
    main()
