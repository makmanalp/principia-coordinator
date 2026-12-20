"""Stdlib reference for the B_k / E_k split of n-166c8c7cee (svenullrich).

Rows: t in [2^k, 2^(k+1)), x = 3t+c, y = 3x+2b in world T_b(n) = n/2 or (3n+b)/2,
with c = 2 for b = 1 and c = 1 otherwise (pair (8t+r, 8t+r+b) after three steps).
Strict rows: 1 + O_i(y) - O_i(x) > 0 for i = 1..k (O_i = odd letters among the first i iterates).
Deadline J(z) = 2N + floor(2 theta sqrt(N) z), N = floor(k/d), d = 2 - log2 3, theta = log2 3 / d.
At a = tau(y) (first i with T^i y = 1), if a <= J and T^a x is outside the target cycle:
  B if T^a x equals T^(a-j) x for some 1 <= j <= min(h, a) (period cutoff h), else E.
Also F, R (x hits 1 by J but y does not, and conversely), as in the note's program.
"""

import math
import sys


def step(n: int, b: int) -> int:
    return (3 * n + b) // 2 if n & 1 else n // 2


def target_cycle(b: int) -> set[int]:
    seen: list[int] = [1]
    n = step(1, b)
    while n != 1:
        seen.append(n)
        n = step(n, b)
    return set(seen)


def deadline(k: int, z: float) -> int:
    # exact N = floor(k/d): largest m with 4^m <= 2^k 3^m
    n = 0
    while 4 ** (n + 1) <= 2**k * 3 ** (n + 1):
        n += 1
    if z == 0:
        return 2 * n
    g = math.log2(3)
    theta = g / (2 - g)
    return 2 * n + math.floor(2 * theta * math.sqrt(n) * z)


def run(k: int, b: int, z: float = 0.0, h: int = 10**9, delta: int = 0) -> dict[str, int]:
    J = deadline(k, z)
    cyc = target_cycle(b)
    c = 2 if b == 1 else 1
    out = {"strict": 0, "F": 0, "R": 0, "B": 0, "E": 0, "J": J}
    for t in range(2**k, 2 ** (k + 1)):
        x = 3 * t + c
        y = 3 * x + 2 * b
        gap = 1
        ok = True
        for _ in range(k):
            gap += (y & 1) - (x & 1)
            if gap <= 0:
                ok = False
                break
            x, y = step(x, b), step(y, b)
        if not ok:
            continue
        out["strict"] += 1
        # restart to keep the full x path from time 0
        x = 3 * t + c
        y = 3 * x + 2 * b
        path: list[int] = []
        hitx = hity = False
        for i in range(J + 1):
            path.append(x)
            hitx = hitx or x == 1
            if not hity and y == 1:
                hity = True
                a = i
            x, y = step(x, b), step(y, b)
        if hity:
            s = a + delta
            while len(path) <= s:
                path.append(step(path[-1], b))
            xs = path[s]
            if xs not in cyc:
                rep = any(path[s - j] == xs for j in range(1, min(h, s) + 1))
                out["B" if rep else "E"] += 1
        out["F"] += hitx and not hity
        out["R"] += hity and not hitx
    return out


if __name__ == "__main__":
    k, b = int(sys.argv[1]), int(sys.argv[2])
    z = float(sys.argv[3]) if len(sys.argv) > 3 else 0.0
    h = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
    dl = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    r = run(k, b, z, h, dl)
    print(k, b, r["J"], r["strict"], r["F"], r["R"], r["B"] + r["E"], r["B"], r["E"])
