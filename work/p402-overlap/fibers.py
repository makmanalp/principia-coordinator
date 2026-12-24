"""Independent replay of n-141b239d75 section 4 (stdlib, exact integers).

Written from the statement, not from the author's recipe: enumerate four
binary rows F^0,F^1,F^3,F^7 in {1,2}^l on a block with clock word
12122 (l=5) or 1212122 (l=7), each row nondecreasing across every clock-1
date (F_i <= F_{i+1} when b_i = 1). Letters X_r(i) = F^r_i - F^0_i.
Fiber key C_r = sum_i 3^(l-1-i) 2^(B_i) (X_r(i) - r X_1(i)) mod 3^l, r=3,7.
Count DISTINCT letter words per fiber.
usage: python3 -I fibers.py [--offsets 1,3,7] [--free] [--l 5|7|both]
"""
from __future__ import annotations

import argparse
import itertools
import math
from collections import Counter

CLOCKS = {5: (1, 2, 1, 2, 2), 7: (1, 2, 1, 2, 1, 2, 2)}
SIZES = {
    5: [13387, 9655, 7863, 4723, 2024, 930, 262, 79, 29, 1],
    7: [772858, 610421, 507607, 348379, 185904, 114872, 54881, 30462, 13372,
        6554, 2601, 1344, 392, 129, 75, 11, 5, 1],
}


def rows(clocks: tuple[int, ...], free: bool) -> list[tuple[int, ...]]:
    out = []
    for f in itertools.product((1, 2), repeat=len(clocks)):
        ok = free or all(
            f[i] <= f[i + 1] for i in range(len(clocks) - 1) if clocks[i] == 1
        )
        if ok:
            out.append(f)
    return out


def histogram(l: int, r2: int, r3: int, free: bool) -> Counter[int]:
    clocks = CLOCKS[l]
    B = [sum(clocks[:i]) for i in range(l)]
    w = [3 ** (l - 1 - i) * 2 ** B[i] for i in range(l)]
    mod = 3**l
    rs = rows(clocks, free)
    # linear encodings of a row: word code (base 27 digits) and weighted sum W
    E = [sum(27**i * f[i] for i in range(l)) for f in rs]
    W = [sum(w[i] * f[i] for i in range(l)) for f in rs]
    seen: set[int] = set()
    fib: Counter[tuple[int, int]] = Counter()
    idx = range(len(rs))
    for a in idx:
        Ea, Wa = E[a], W[a]
        for b in idx:
            d1e, d1w = E[b] - Ea, W[b] - Wa
            for c in idx:
                d3e, d3w = E[c] - Ea, W[c] - Wa
                base = 9 * d1e + 3 * d3e
                c3 = (d3w - r2 * d1w) % mod
                for d in idx:
                    code = base + (E[d] - Ea)  # injective: digits in -13..13
                    if code in seen:
                        continue
                    seen.add(code)
                    c7 = (W[d] - Wa - r3 * d1w) % mod
                    fib[(c3, c7)] += 1
    print(f"l={l}: rows={len(rs)} distinct words={len(seen)} fibers={len(fib)}")
    return Counter(fib.values())


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offsets", default="1,3,7")
    ap.add_argument("--free", action="store_true")
    ap.add_argument("--l", default="both")
    ns = ap.parse_args()
    o1, o2, o3 = (int(x) for x in ns.offsets.split(","))
    assert o1 == 1
    ls = [5, 7] if ns.l == "both" else [int(ns.l)]
    a = math.log2(3)
    f = {5: 7 * a - 11, 7: 8 - 5 * a}
    for l in ls:
        h = histogram(l, o2, o3, ns.free)
        Ns = [h.get(s, 0) for s in range(1, max(h) + 1)]
        print(f"  N_s = {Ns}")
        if (o2, o3) == (3, 7) and not ns.free:
            print(f"  matches note: {Ns == SIZES[l]}")
        for alpha in (3 / 8,):
            Z = sum(n * s ** (1 + 1 / alpha) for s, n in h.items())
            print(f"  alpha={alpha}: alpha*log3 Z = {alpha * math.log(Z, 3):.6f}")
        print(f"  f_{l} = {f[l]:.6f}")


if __name__ == "__main__":
    main()
