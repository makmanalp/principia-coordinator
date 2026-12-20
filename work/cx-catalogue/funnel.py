"""Cheap test for target T3 (no late funnels). Stdlib only.

w_N(a) = fraction of starts n <= N (n >= a) whose shortcut orbit passes through a.
Prints, per dyadic block [2^j, 2^(j+1)), the largest w_N(a) over a not divisible by 3,
for 3x+1 and, as a control with a second class, for 3x+5 (starts prime to 5).
Finite N only: this is an empirical proxy for predWeight, not the liminf.

Usage: python3 -I funnel.py [LOG2N]   (default 18)
"""
from __future__ import annotations

import sys


def run(d: int, n_max: int, cap: int) -> list[tuple[int, float, int]]:
    hits = [0] * (cap + 1)
    for n in range(1, n_max + 1):
        if d > 1 and n % d == 0:
            continue
        x = n
        seen_small: set[int] = set()
        while True:
            if x <= cap:
                if x in seen_small:
                    break
                seen_small.add(x)
                hits[x] += 1
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
    rows = []
    j = 4
    while (1 << (j + 1)) <= cap:
        best_a, best_w = 0, 0.0
        for a in range(1 << j, 1 << (j + 1)):
            if a % 3 == 0 or hits[a] == 0:
                continue
            total = n_max - a + 1
            if d > 1:
                total -= n_max // d - (a - 1) // d
            w = hits[a] / total
            if w > best_w:
                best_a, best_w = a, w
        rows.append((j, best_w, best_a))
        j += 1
    return rows


def main() -> None:
    lg = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    n_max = 1 << lg
    cap = 1 << (lg - 3)
    for d in (1, 5):
        print(f"3x+{d}, N = 2^{lg}: block j, max weight, argmax a")
        for j, w, a in run(d, n_max, cap):
            print(f"  {j:2d} {w:.4f} {a}")


if __name__ == "__main__":
    main()
