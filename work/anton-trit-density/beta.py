"""The universal one-ancestor function beta(d) (anton's split: one ancestor y at price d contributes
exactly the Haar mass of B_d = {Y : some reversed word w legal at Y has d 2^G(w) < 3^|w|}, whatever y is).

beta_r(d): exact union mass with |w| <= r (lower bound, sweep from tritdensity.Sweep).
S_J(d):    sum over first-crossing words |w| <= J of 3^-|w| (no overlaps removed): beta <= S_inf < d^-2.
"""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tritdensity import Sweep, crosses  # noqa: E402


def beta_r(m: int, i: int, r: int) -> float:
    sw = Sweep(i, r, 1)
    sw.run({(0, 1): (m, 0)})
    return sw.covered / 3**r


def s_sum(m: int, i: int, J: int) -> float:
    """sum_{first-crossing words, |w|<=J} 3^-|w| at price 2^m/3^i (exact integer counts)."""
    alive = {0: 1}
    tot = 0.0
    for j in range(1, J + 1):
        new: dict[int, int] = {}
        fc = 0
        for G, cnt in alive.items():
            g = 1
            while (1 << (m + G + g + (J - j))) < 3 ** (i + J):
                if crosses(m + G + g, i + j):
                    fc += cnt
                else:
                    new[G + g] = new.get(G + g, 0) + cnt
                g += 1
        tot += fc / 3**j
        alive = new
    return tot


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--i", type=int, default=10)
    ap.add_argument("--m", type=int, nargs="+", default=list(range(16, 23)))
    ap.add_argument("--r", type=int, nargs="+", default=[12, 16])
    ap.add_argument("--J", type=int, default=200)
    a = ap.parse_args()
    print("d | " + " | ".join(f"beta_{r}" for r in a.r) + f" | S_{a.J} | d^-2 | d^2*beta_last | d^2*S")
    for m in a.m:
        d = 2**m / 3**a.i
        bs = [beta_r(m, a.i, r) for r in a.r]
        s = s_sum(m, a.i, a.J)
        print(f"{d:.3f} | " + " | ".join(f"{b:.6f}" for b in bs) + f" | {s:.6f} | {d**-2:.6f} | {d * d * bs[-1]:.4f} | {d * d * s:.4f}", flush=True)


if __name__ == "__main__":
    main()
