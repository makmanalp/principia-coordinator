"""All admissible two-level words at a shape whose cycle has denominator dividing |c|/g (meet in the middle).

A word f gives the cycle of x -> (3x + c)/2^e with rank value Y(0) = N(f) = sum_i A_i f_i,
A_i = 3^(K-1-i) 2^floor(iS/K); dividing out G = gcd(|c|, N) gives a primitive two-level cycle of
3x + d with d = c/G.  We list every admissible word with g | N(f) for one divisor g of |c|
(so |d| divides |c|/g), then compute d, the cycle and its switch count exactly.
usage: python3 -I mitm.py K S [target_expected_words [g]]
"""
from __future__ import annotations

import math
import random
import statistics
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from factor import divisors, factor
from twolevel import Shape


def extend(states: list[tuple[int, int]], a: int, g: int, constrained: bool) -> list[tuple[int, int]]:
    """Append one date with coefficient a; states are (sum mod g, bits) with bit 1 <=> f = 2."""
    a2 = 2 * a
    if constrained:  # previous date has clock 1: (2,1) is forbidden
        ones = [((s + a) % g, b << 1) for s, b in states if not b & 1]
    else:
        ones = [((s + a) % g, b << 1) for s, b in states]
    twos = [((s + a2) % g, (b << 1) | 1) for s, b in states]
    return ones + twos


def uniform_word(sh: Shape, rng: random.Random) -> list[int]:
    """Uniform admissible word: in rank order the constraints are the disjoint pairs (r, r+S-K), r < 2K-S."""
    K, S = sh.K, sh.S
    F = [1 + rng.getrandbits(1) for _ in range(K)]
    for r in range(2 * K - S):
        F[r], F[r + S - K] = rng.choice(((1, 1), (1, 2), (2, 2)))
    return [F[sh.rank[i]] for i in range(K)]


def main() -> None:
    K, S = int(sys.argv[1]), int(sys.argv[2])
    target = float(sys.argv[3]) if len(sys.argv) > 3 else 2000.0
    t0 = time.time()
    sh = Shape(K, S)
    c = abs(sh.c)
    n_words = 3 ** (2 * K - S) * 2 ** (2 * S - 3 * K)
    fac = factor(c)
    g = min(divisors(fac), key=lambda d: abs(math.log(n_words / d) - math.log(target)))
    if len(sys.argv) > 4:
        g = int(sys.argv[4])  # explicit divisor of |c|
        assert c % g == 0
    A = [pow(3, K - 1 - i, g) * pow(2, sh.fl[i], g) % g for i in range(K)]
    m = K // 2
    while sh.w[m - 1] != 2:
        m -= 1
    left: list[tuple[int, int]] = [(A[0] % g, 0), (2 * A[0] % g, 1)]
    for i in range(1, m):
        left = extend(left, A[i], g, sh.w[i - 1] == 1)
    table: dict[int, list[int]] = {}
    for s, b in left:
        table.setdefault(s, []).append(b)
    n_left = len(left)
    del left
    right: list[tuple[int, int]] = [(A[m] % g, 0), (2 * A[m] % g, 1)]
    for i in range(m + 1, K):
        right = extend(right, A[i], g, sh.w[i - 1] == 1)
    sols: list[list[int]] = []
    wrap = sh.w[K - 1] == 1
    for s, b in right:
        hit = table.get((-s) % g)
        if hit:
            for lb in hit:
                f = [1 + ((lb >> (m - 1 - i)) & 1) for i in range(m)] + [1 + ((b >> (K - 1 - i)) & 1) for i in range(m, K)]
                if wrap and f[K - 1] == 2 and f[0] == 1:
                    continue
                sols.append(f)
    n_right = len(right)
    del right, table
    cycles: dict[tuple[int, int], list[int]] = {}
    sw_sol = []
    for f in sols:
        assert sh.admissible(f)
        y = sh.horner(f)
        assert y % g == 0
        G = math.gcd(c, y)
        d = c // G
        xs = []
        for i in range(K):
            xs.append(y // f[i] // G)
            y = (3 * y + sh.c * f[i]) >> sh.w[i]
        key = (d, min(xs))
        sw = sh.switches(f)
        sw_sol.append(sw / K)
        cycles.setdefault(key, [0, sw])[0] += 1
    rng = random.Random(7)
    sw_all = [sh.switches(uniform_word(sh, rng)) / K for _ in range(4000)]
    T = (2 / 3) * (math.log(2) + 1 / K) / abs(sh.lam)
    print(f"shape K={K} S={S} sign={'+' if sh.c > 0 else '-'} K^1.4|Lam|={K**1.4*abs(sh.lam):.3f} |c|={c} = {fac}")
    print(f" words={n_words} g={g} expected={n_words / g:.1f} found={len(sols)} (halves {n_left}/{n_right}, {time.time() - t0:.0f}s)")
    if sols:
        print(f" switch density: solutions mean={statistics.mean(sw_sol):.4f} sd={statistics.pstdev(sw_sol):.4f}; uniform words mean={statistics.mean(sw_all):.4f} sd={statistics.pstdev(sw_all):.4f}")
        byd: dict[int, list[int]] = {}
        for (d, xmin), (mult, sw) in cycles.items():
            byd.setdefault(d, []).append(sw)
        print(f" distinct primitive cycles={len(cycles)} (two-level rotations per cycle: mean {len(sols) / len(cycles):.2f})")
        for d in sorted(byd)[:6]:
            n0 = math.log(d * T, 3)
            print(f"  |d|={d}: {len(byd[d])} cycles, n0=log3(|d|T)={n0:.1f} = {n0 / K:.3f} K, switches/K min..max {min(byd[d]) / K:.3f}..{max(byd[d]) / K:.3f}")
    else:
        print(f" switch density: uniform words mean={statistics.mean(sw_all):.4f}")


if __name__ == "__main__":
    main()
