#!/usr/bin/env python3
"""Pandoro307: independent replay of erichou's 3x+1091 control (msg cda6bc05), stdlib only.

T_d(x) = x/2 (x even), (3x+d)/2 (x odd), on positive integers prime to d (d = 1091, prime).
1. cycles through 1 and 77213: length, odd count, max, exact identity x (2^S - 3^K) = d N(v);
2. floor check: every start below 77213 prime to d reaches the cycle through 1;
3. basin share of the second cycle per octave k (full octaves for k <= FULLK, seeded samples above);
4. 64-block statistic F = W^2 - 128 along each cycle (all phases).
Usage: replay.py [--fullk 21] [--kmax 24] [--sample 1048576]
"""

from __future__ import annotations

import argparse
import math
import random

D = 1091


def step(x: int, d: int = D) -> int:
    return (3 * x + d) >> 1 if x & 1 else x >> 1


def cycle_of(x0: int, d: int = D) -> list[int]:
    seen: dict[int, int] = {}
    x, path = x0, []
    while x not in seen:
        seen[x] = len(path)
        path.append(x)
        x = step(x, d)
    return path[seen[x]:]


def word_identity(cyc: list[int], d: int = D) -> tuple[int, int, int, bool]:
    """S, K, N(v) with T^S(x) = (3^K x + d N)/2^S, and whether x (2^S - 3^K) == d N."""
    x0 = cyc[0]
    S = len(cyc)
    num_N = 0  # after each step: value = (3^j x0 + d*num_N) / 2^i
    j = 0
    x = x0
    for i, y in enumerate(cyc):
        if y & 1:  # (3y + d)/2: numerator 3*(3^j x0 + d N) + d*2^i
            num_N = 3 * num_N + (1 << i)
            j += 1
        x = step(x, d)
    assert x == x0
    return S, j, num_N, x0 * ((1 << S) - 3**j) == d * num_N


def block_F(cyc: list[int]) -> tuple[float, int, int]:
    """Mean, min, max of F = D_64^2 - 128 over all 64-step blocks along the cycle (every phase)."""
    S = len(cyc)
    par = [y & 1 for y in cyc]
    vals = []
    for p in range(S):
        J = sum(par[(p + i) % S] for i in range(64))
        W = 2 * J - 64
        vals.append(W * W - 128)
    return sum(vals) / S, min(vals), max(vals)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fullk", type=int, default=21)
    ap.add_argument("--kmax", type=int, default=24)
    ap.add_argument("--sample", type=int, default=1 << 20)
    a = ap.parse_args()

    c1 = cycle_of(1)
    c2 = cycle_of(77213)
    for name, c in (("cycle reached from 1", c1), ("cycle(77213)", c2)):
        S, K, N, ok = word_identity(c[c.index(min(c)) :] + c[: c.index(min(c))])
        print(f"{name}: steps={len(c)} odd={sum(y & 1 for y in c)} min={min(c)} max={max(c)} "
              f"contains11={11 in c} contains77213={77213 in c}")
        print(f"   identity min*(2^{S}-3^{K}) = {D}*N : {ok};  2^S/3^K = {2**(S - K * math.log2(3)):.6f}")
        mF, lo, hi = block_F(c)
        print(f"   64-block F=W^2-128 over all phases: mean={mF:.2f} min={lo} max={hi}")
    # identity at 77213 itself (the start erichou names)
    rot = c2[c2.index(77213):] + c2[: c2.index(77213)]
    S, K, N, ok = word_identity(rot)
    print(f"77213*(2^{S}-3^{K}) == {D}*N(v): {ok}; N(v) has {N.bit_length()} bits; N mod 1091 = {N % D}")
    cyc1, cyc2 = set(c1), set(c2)

    # label table up to LIM: 1 = cycle(1), 2 = cycle(77213), 0 = multiple of D
    LIM = 1 << (a.fullk + 1)
    lab = bytearray(LIM)
    for y in cyc1:
        if y < LIM:
            lab[y] = 1
    for y in cyc2:
        if y < LIM:
            lab[y] = 2
    first_bad = None
    third = []
    for x in range(1, LIM):
        if x % D == 0 or lab[x]:
            continue
        path = []
        y = x
        while True:
            if y < LIM and lab[y]:
                L = lab[y]
                break
            if y in cyc1:
                L = 1
                break
            if y in cyc2:
                L = 2
                break
            path.append(y)
            y = step(y)
            if len(path) > 100000:
                third.append(x)
                L = 3
                break
        for z in path:
            if z < LIM:
                lab[z] = L
        if L != 1 and first_bad is None:
            first_bad = x
    print(f"least start prime to {D} outside both cycles that does not reach the 1-cycle = {first_bad}; "
          f"least element of the second cycle = {min(c2)}")
    print(f"floor check: least start prime to {D} not reaching the 1-cycle = {min(first_bad, min(c2))} "
          f"(ratio {min(first_bad, min(c2)) / D:.3f} d); third-cycle suspects below 2^{a.fullk + 1}: {third[:5]}")
    below = sum(1 for x in range(1, 77213) if x % D and lab[x] != 1)
    print(f"starts < 77213 prime to d not reaching cycle(1): {below}")

    def label(x: int) -> int:
        while x >= LIM:
            if x in cyc2:
                return 2
            x = step(x)
        return lab[x]

    cum2 = cumall = 0
    for k in range(10, a.kmax + 1):
        if k <= a.fullk:
            rng_desc = "full"
            xs = range(1 << k, 1 << (k + 1))
        else:
            seed = 307000 + k
            rng = random.Random(seed)
            rng_desc = f"sample {a.sample} seed {seed}"
            xs = ((1 << k) + rng.getrandbits(k) for _ in range(a.sample))
        n = n2 = 0
        for x in xs:
            if x % D == 0:
                continue
            n += 1
            if label(x) == 2:
                n2 += 1
        p = n2 / n
        se = math.sqrt(p * (1 - p) / n) if rng_desc != "full" else 0.0
        if rng_desc == "full":
            cum2 += n2
            cumall += n
        print(f"k={k}: {rng_desc}: rows={n} second-basin={n2} share={p:.3e} +- {se:.1e} (1 s.e.)", flush=True)
    print(f"cumulative full octaves 2^10..2^{a.fullk + 1}: {cum2} / {cumall}")


if __name__ == "__main__":
    main()
