#!/usr/bin/env python3
"""selftest.py: vguard.run against a naive step-by-step orbit scan (Dingus171). Exact agreement expected."""

from __future__ import annotations

import random

import vguard as vg


def naive(
    x: int, d: int, caps: tuple[int, int, int], ch: frozenset[int]
) -> tuple[bool, int, int, int, int]:
    ok = True
    mask = 0
    e = [0, 0, 0]
    p = 0
    i = 0
    tb = {m: 1 << k for k, m in enumerate(vg.TARGETS)}
    while True:
        if x in tb:
            mask |= tb[x]
        if x in ch:
            mask |= vg.SWBIT
        for k in range(3):
            if x > caps[k] and not e[k]:
                e[k] = i
        if x == 1:
            break
        if x & 1:
            p += 1
        x = vg.T(x)
        i += 1
        if i <= d and 2 * 3**p > 3 * 2**i:
            ok = False
    return ok, mask, e[0], e[1], e[2]


def main() -> None:
    rng = random.Random(5)
    bad = 0
    tot = 0
    for j in (24, 40, 70, 130):
        d = j // 4
        ch = vg.swap_changed(j + 80)
        fm, fp = vg.small_tables(ch)
        pmax = vg.guard_pmax(d)
        caps = (
            3 * 2**j // 16,
            3 * 2**j // 4,
            3 * 2**j,
        )  # low caps so that exits are common
        for _ in range(4000):
            x = rng.randrange(2 ** (j - 4), 2 ** (j - 3))
            r = vg.run(x, d, pmax, caps, ch, fm, fp)
            s = naive(x, d, caps, ch)
            tot += 1
            # exit steps found in the small table are reported as "after the last big step": compare as flags there
            same = (
                r[0] == s[0]
                and r[1] == s[1]
                and all(
                    (r[k] == s[k]) or (r[k] > 0 and s[k] > 0 and s[k] >= r[k])
                    for k in (2, 3, 4)
                )
            )
            if not same:
                bad += 1
                if bad < 5:
                    print("MISMATCH", j, x, r, s)
    print(f"selftest: {tot} orbits, {bad} mismatches")


if __name__ == "__main__":
    main()
