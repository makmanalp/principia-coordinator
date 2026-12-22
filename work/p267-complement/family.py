"""The X Y^n subfamily: membership in the complement, and the final inequality on genuine cycles.  Pandoro267.

Final inequality (paper, n-? this run): an integer cycle of 3x+d (d coprime to 6) whose word is a rotation of X Y^n has
    K - H(X) - H(Y) < 1 + log2(d K / 3) + 2 log2(1/delta),   H(U) = max(s_U, gamma k_U), delta = D / 2^S.
Usage: python3 -I family.py
"""

from __future__ import annotations

import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from complement import GAMMA, block_data, classify, factorisations  # noqa: E402
from worlds import find_cycles  # noqa: E402


def H(U: str, q: int = 3) -> float:
    return max(len(U), math.log2(q) * U.count("1"))


def margin(w: str, d: int, q: int = 3, mutate: bool = False) -> tuple[float, str]:
    """min over factorisations of RHS - LHS (must be > 0 on a genuine cycle).  mutate: Lemma B without its height
    factor Xmax (negative control: this too-strong inequality must be violated by some genuine cycle)."""
    S, K = len(w), w.count("1")
    D = 2**S - q**K
    delta = D / 2**S
    best, arg = math.inf, ""
    for X, Y, n in factorisations(w):
        if mutate:  # Lemma B with the height factor Xmax dropped: claims D < 2^(1 + H(X) + H(Y))
            v = (1 + H(X, q) + H(Y, q)) - math.log2(D)
        else:
            v = (1 + math.log2(d * K / q) + 2 * math.log2(1 / delta)) - (
                K - H(X, q) - H(Y, q)
            )
        if v < best:
            best, arg = v, f"X={X} Y={Y} n={n}"
    return round(best, 3), arg


def main() -> None:
    print(
        "== margins RHS - LHS of the final inequality on genuine cycles (positive = consistent, as it must be)"
    )
    worst: list[tuple[float, str]] = []
    mut_viol: list[str] = []
    ncyc = ncomp = 0
    for q, d, nmax, cap in (
        (3, 5, 2000, 10**30),
        (3, 7, 2000, 10**30),
        (3, 11, 3000, 10**30),
        (3, 13, 3000, 10**30),
        (3, 31, 3000, 10**30),
        (3, 37, 3000, 10**30),
        (3, 233, 6000, 10**30),
        (3, 269, 6000, 10**30),
        (5, 1, 200, 10**12),
    ):
        for m, w in find_cycles(q, d, nmax, cap):
            if (
                2 ** len(w) <= q ** w.count("1")
                or m % d == 0
                and m > 1
                and q == 3
                and d > 1
                and False
            ):
                continue
            comp = not classify(w)["single"]
            ncyc += 1
            ncomp += comp
            mg = margin(w, d, q)
            worst.append(
                (
                    mg[0],
                    f"{q}x+{d} min {m} S={len(w)} K={w.count('1')} complement={comp} {mg[1]}",
                )
            )
            mm = margin(w, d, q, mutate=True)
            if mm[0] <= 0:
                mut_viol.append(f"{q}x+{d} min {m} S={len(w)} {mm}")
    worst.sort()
    print(
        f"  genuine positive cycles tested {ncyc} (complement {ncomp}); smallest margins:"
    )
    for v, t in worst[:6]:
        print(f"   {v:.3f}  {t}")
    print(f"  all margins > 0: {all(v > 0 for v, _ in worst)}")
    print(
        f"  negative control (Lemma B without the factor Xmax): violated by {len(mut_viol)} genuine cycles; first {mut_viol[:3]}"
    )
    print(
        "== X Y^n with a complement seed X and balanced Y: in the complement?  (S, K, complement, H(X)+H(Y))"
    )
    for X in ("11101100", "1110110010"):
        for Y in ("10", "110", "11010", "10110110", "1011011010110110110"):
            row = []
            for n in range(1, 7):
                w = X + Y * n
                row.append(("C" if not classify(w)["single"] else "r"))
            print(
                f"  X={X} Y={Y}: n=1..6 -> {''.join(row)}  H(X)+H(Y)={H(X) + H(Y):.2f}"
            )
    print(f"gamma={GAMMA:.6f}; R,D of 11101100: {block_data('11101100')}")


if __name__ == "__main__":
    main()
