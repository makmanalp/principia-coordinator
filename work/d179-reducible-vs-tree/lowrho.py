#!/usr/bin/env python3
"""Red words in the cycle range whose longest circular repeat is below S/gamma, gamma = log 3 / log(3/2) (stdlib).

Threshold 0.3704 = 10/27 (Pusalkar 23.1(1) slope 2.7); 1/gamma = 0.36907 (our Theorem 2 / Pusalkar 24.1(a) slope).
Prints, per S, the number of in-range Red words with rho < 10/27 and their run-length shapes.
"""
from __future__ import annotations

import importlib.util
import itertools
import os
import sys

_spec = importlib.util.spec_from_file_location("repeats", os.path.join(os.path.dirname(os.path.abspath(__file__)), "repeats.py"))
assert _spec and _spec.loader
R = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(R)
C = R.C


def rle(w: str) -> str:
    return " ".join(f"{ch}^{len(list(g))}" for ch, g in itertools.groupby(w))


if __name__ == "__main__":
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    red = C.red_backward(smax)
    tot = low = below_third = 0
    for s in range(8, smax + 1):
        rr = [w for w in red.get(s, ()) if C.in_range(w)]
        lows = []
        for w in rr:
            lr = R.longest_repeat(w)
            if 27 * lr < 10 * s:
                lows.append((lr, w))
            if 3 * lr < s - 1:
                below_third += 1
        tot += len(rr)
        low += len(lows)
        print(s, len(rr), len(lows), "; ".join(f"L={lr}: {rle(w)}" for lr, w in sorted(lows)[:4]), flush=True)
    print(f"total in-range Red S<={smax}: {tot}; with rho < 10/27: {low}; with longest repeat < (S-1)/3: {below_third}")
