"""Cheap test for target T1 (rational-cycle denominator growth). Stdlib only.

For every primitive binary necklace w (Lyndon word) of length A <= AMAX with k ones, the
rational cycle of the shortcut map T (x/2, (3x+1)/2) with parity word w has the point
x_w = P(w)/D, D = 2^A - 3^k, P(w) = sum_i 3^(k-1-i) 2^(d_i), d_i = time index of the i-th one.
The word is a cycle of the world 3x+d exactly for d = |D|/gcd(P, D) (Lagarias 1990).
rho(w) = log gcd(P, D) / log |D|; rho = 1 means an integer 3x+1 cycle (positive if D > 0).

Usage: python3 -I gcd_exponent.py [AMAX]   (default 22)
"""
from __future__ import annotations

import sys
from math import comb, gcd, log


def lyndon_words(n: int):
    """Duval: all binary Lyndon words of length <= n, as lists."""
    w = [-1]
    while w:
        w[-1] += 1
        yield w
        m = len(w)
        while len(w) < n:
            w.append(w[len(w) - m])
        while w and w[-1] == 1:
            w.pop()


def main() -> None:
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    pow3 = [3**i for i in range(amax + 1)]
    best: dict[tuple[int, int], tuple[float, str, int, int, int]] = {}
    integer_cycles: list[tuple[int, int, int, str]] = []
    small_world: dict[int, int] = {}
    nwords = 0
    for w in lyndon_words(amax):
        a = len(w)
        k = sum(w)
        if k == 0:
            continue
        d_big = (1 << a) - pow3[k]
        p = 0
        for t, bit in enumerate(w):  # fold: x -> 3x + 2^t at an odd step
            if bit:
                p = 3 * p + (1 << t)
        nwords += 1
        g = gcd(p, abs(d_big))
        world = abs(d_big) // g
        sign = 1 if d_big > 0 else -1
        if world == 1:
            integer_cycles.append((a, k, sign * p // abs(d_big), "".join(map(str, w))))
        if world <= 13:
            small_world[sign * world] = small_world.get(sign * world, 0) + 1
        if abs(d_big) > 1:
            rho = log(g) / log(abs(d_big))
            key = (a, sign)
            if key not in best or rho > best[key][0]:
                best[key] = (rho, "".join(map(str, w)), k, d_big, world)
    print(f"primitive necklaces examined: {nwords} (A <= {amax})")
    print("integer cycles found (A, k, a cycle point, word):")
    for row in sorted(integer_cycles):
        print("  ", row)
    print("necklaces per small world d (sign = sign of D):", dict(sorted(small_world.items())))
    print("A sign rho_max  k  log2|D|  world d  entropy_ratio  word")
    for (a, sign), (rho, word, k, d_big, world) in sorted(best.items()):
        ent = log(comb(a, k) / a, 2) / log(abs(d_big), 2) if comb(a, k) > a else 0.0
        print(f"{a:2d} {sign:+d} {rho:.4f} {k:2d} {log(abs(d_big), 2):7.2f} {world:>12d} {ent:.3f} {word}")


if __name__ == "__main__":
    main()
