"""Pandoro418: test the residue lemma of n-981bf06d26 on 3x+c cycles (CONTROLS row 1).

Written from the note's statements, not from any author code.
For every primitive cycle of x -> (3x+c)/2^v2(3x+c) (odd x, c odd, 3 not | c, gcd(cycle, c) = 1),
|c| <= CMAX, start values |x0| < XMAX:
  g = gcd_{i<j} |x_i - x_j| / 2 ; d = ord_g(2) when g odd > 1
  (a) g > 1  =>  every e_i == 1 mod d          [note: needs e = 1 at the odd minimum, true for 3x+1 with m > 1]
  (b) all e_i odd  =>  3 | g
  (c) M/m where M = (3P+c)/2 (shortcut peak), m = min x (positive cycles only)
Output: counts plus every exception with its witness.
"""

from __future__ import annotations

import math
import sys
from functools import reduce


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def step(x: int, c: int) -> tuple[int, int]:
    y = 3 * x + c
    e = v2(y)
    return y >> e, e


def cycle_of(x: int, c: int, cap: int = 4000) -> tuple[list[int], list[int]] | None:
    seen: set[int] = set()
    for _ in range(cap):
        if x in seen:
            break
        seen.add(x)
        x, _ = step(x, c)
        if abs(x) > 10**18:
            return None
    else:
        return None
    # x is on the cycle; rotate to the minimum (by value; for negative cycles: min |x| is irrelevant, use min value)
    xs = [x]
    y, _ = step(x, c)
    while y != x:
        xs.append(y)
        y, _ = step(y, c)
    x0 = min(xs, key=abs) if xs[0] < 0 else min(xs)
    xs, es = [x0], []
    y = x0
    while True:
        y, e = step(y, c)
        es.append(e)
        if y == x0:
            break
        xs.append(y)
    return xs, es


def order2(g: int) -> int:
    d, t = 1, 2 % g
    while t != 1:
        t = t * 2 % g
        d += 1
    return d


def main(cmax: int, xmax: int) -> None:
    n_cyc = n_g = n_a_ok = 0
    exc_a: list[str] = []
    exc_b: list[str] = []
    n_b = 0
    n_bad_emin1 = 0
    ratios_g: list[float] = []
    ratios_1: list[float] = []
    for c in range(-cmax - 1 + (cmax % 2), cmax + 1, 2):
        if c % 3 == 0 or c % 2 == 0:
            continue
        found: set[tuple[int, ...]] = set()
        for s in range(1, xmax, 2):
            r = cycle_of(s, c)
            if r is None:
                continue
            xs, es = r
            key = tuple(sorted(xs))
            if key in found:
                continue
            found.add(key)
            K = len(xs)
            if K < 2:
                continue
            if reduce(math.gcd, xs, abs(c)) != 1:
                continue  # not primitive
            if xs[0] < 0:
                continue  # a negative cycle of 3x+c is the negated positive cycle of 3x-c: counted there
            n_cyc += 1
            g = reduce(math.gcd, [abs(a - xs[0]) // 2 for a in xs[1:]], 0)
            e_min = es[0]  # cycle starts at its minimum (positive) / min |x| (negative)
            pos = xs[0] > 0
            if all(e % 2 == 1 for e in es):
                n_b += 1
                if g % 3 != 0:
                    exc_b.append(f"c={c} K={K} m={xs[0]} g={g} es={es}")
            if pos:
                m, P = min(xs), max(xs)
                M = (3 * P + c) / 2
                (ratios_g if g > 1 else ratios_1).append(M / m)
            if g > 1:
                n_g += 1
                if g % 2 == 0:
                    n_bad_emin1 += e_min == 1
                    exc_a.append(f"EVEN g: c={c} K={K} m={xs[0]} g={g} es={es}")
                    continue
                d = order2(g)
                bad = [e for e in es if (e - 1) % d]
                # residue class: all x == r mod g; lemma says r == -c mod g when e_min = 1
                r = xs[0] % g
                if bad:
                    n_bad_emin1 += e_min == 1
                    exc_a.append(
                        f"c={c} K={K} x0={xs[0]} e_at_x0={e_min} g={g} d={d} r={r} (-c mod g={(-c) % g}) es={es}"
                    )
                else:
                    n_a_ok += 1
    print(f"|c|<={cmax}, starts |x|<{xmax}: primitive cycles K>=2: {n_cyc}")
    print(f"(a) cycles with g>1: {n_g}; e_i==1 mod ord_g(2) holds on {n_a_ok}; exceptions {len(exc_a)}")
    print(f"    exceptions whose odd minimum has e = 1 (the note's hypothesis): {n_bad_emin1}")
    for s in exc_a[:40]:
        print("   A-exc", s)
    print(f"(b) cycles with all e_i odd: {n_b}; 3 not | g: {len(exc_b)}")
    for s in exc_b[:20]:
        print("   B-exc", s)
    def summ(v: list[float]) -> str:
        if not v:
            return "none"
        v = sorted(v)
        return f"n={len(v)} min={v[0]:.2f} median={v[len(v)//2]:.2f} max={v[-1]:.2f} frac(M/m>36)={sum(x>36 for x in v)/len(v):.3f}"
    print("(c) positive cycles, M/m with g>1:", summ(ratios_g))
    print("    positive cycles, M/m with g=1:", summ(ratios_1))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
