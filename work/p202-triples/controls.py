"""Pandoro202: planted controls for analyze.py, written in counts.c's format (stdlib, typed).

gauss (the test must say YES): 32 columns x_r(n) = [Z_r(n) > h_r], Z a 3-factor Gaussian vector,
  n = 1..X iid; then p_ijl is exactly the Gaussian orthant function of the pair data (copula exact).
xor (the test must say NO): 6 fair bits b_0..b_5 and 32 columns = XOR over distinct subsets of size
  1..3; all pairs are independent fair (p_ij = 1/4), while p_ijl = 0 for dependent triples
  (S_i ^ S_j = S_l) and 1/8 otherwise: equal pair data, different triple counts.
Usage: python3 -I controls.py gauss|xor logX seed X1 X2 ... > file  (label name = control name, k = 5)
"""
from __future__ import annotations

import random
import sys
from itertools import combinations


def main() -> None:
    kind, logX, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    cps = [int(a) for a in sys.argv[4:]]
    X = 1 << logX
    rng = random.Random(seed)
    C = 32
    bits: list[list[str]] = [[] for _ in range(C)]
    if kind == "gauss":
        F = 3
        load = []
        for _ in range(C):
            v = [rng.uniform(-1, 1) for _ in range(F)]
            s = sum(a * a for a in v) ** 0.5
            scale = rng.uniform(0.3, 0.95) / s
            load.append([a * scale for a in v])
        resid = [(1 - sum(a * a for a in v)) ** 0.5 for v in load]
        h = [rng.uniform(-1.0, 1.0) for _ in range(C)]
        for _ in range(X):
            g = [rng.gauss(0, 1) for _ in range(F)]
            for r in range(C):
                z = sum(a * b for a, b in zip(load[r], g)) + resid[r] * rng.gauss(0, 1)
                bits[r].append("1" if z > h[r] else "0")
    else:
        subsets = [s for size in (1, 2, 3) for s in combinations(range(6), size)]
        rng.shuffle(subsets)
        masks = [sum(1 << b for b in s) for s in subsets[:C]]
        for _ in range(X):
            w = rng.getrandbits(6)
            for r in range(C):
                bits[r].append("1" if bin(w & masks[r]).count("1") % 2 else "0")
    cols = [int("".join(reversed(b)), 2) for b in bits]  # bit n-1 = sample n
    masks_x = [(1 << x) - 1 for x in cps]

    def cnt(v: int) -> str:
        return " ".join(str((v & m).bit_count()) for m in masks_x)

    print(f"L {kind} 5")
    for r in range(C):
        print(f"S {r} {cnt(cols[r])}")
    for i, j in combinations(range(C), 2):
        print(f"P {i} {j} {cnt(cols[i] & cols[j])}")
    for i, j, l in combinations(range(C), 3):
        print(f"T {i} {j} {l} {cnt(cols[i] & cols[j] & cols[l])}")


if __name__ == "__main__":
    main()
