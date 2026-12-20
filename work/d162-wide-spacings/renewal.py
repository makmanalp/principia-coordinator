"""Renewal (two-window) visitor of a two-block code {u, v}:  P_{u,v}(z) = z^|v| + 2^(tau_v - tau_u) z^|u| - 2^tau_v
(|w| = number of gaps of w, tau_w = sum of its gaps; tau_v > tau_u).  It is anton's visitor for {A, B}.
Checks exactly, on every factor of {u,v}^*, that the value is a power of two and the output dates increase.
usage: renewal.py   (prints a table for r > 2s).  Stdlib only.
"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import blocks as BL  # noqa: E402


def gaps(word: str, s: int, r: int) -> list[int]:
    out: list[int] = []
    for ch in word:
        out += [1] * ((s if ch == "A" else r) - 1) + [2]
    return out


def valid(s: int, r: int, u: str, v: str) -> bool:
    gu, gv = gaps(u, s, r), gaps(v, s, r)
    lu, lv, tu, tv = len(gu), len(gv), sum(gu), sum(gv)
    if not (lu < lv and tu < tv):
        return False
    prev: dict[tuple[int, ...], int] = {}
    for f in BL.lang_factors(s, r, lv + 2, [u, v]):
        t = [0]
        for g in f:
            t.append(t[-1] + g)
        w = []
        for i in (0, 1):
            val = 2 ** t[i + lv] + 2 ** (tv - tu) * 2 ** t[i + lu] - 2 ** tv * 2 ** t[i]
            if val <= 0 or val & (val - 1):
                return False
            w.append(val.bit_length() - 1)
        if w[1] <= w[0]:
            return False
    return True


if __name__ == "__main__":
    codes = [("A", "B"), ("B", "AB"), ("A", "AB"), ("AB", "AAB"), ("AAB", "AAAB"), ("AAAB", "AAAAB"),
             ("AB", "ABB"), ("ABB", "ABBB"), ("AB", "AABB"), ("AAB", "ABB"), ("B", "AAB"), ("AB", "AAAB")]
    pairs = [(1, 2), (2, 3), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (3, 10)]
    print("code".ljust(14) + " ".join(f"({s},{r})".ljust(7) for s, r in pairs))
    for u, v in codes:
        print(f"{{{u},{v}}}".ljust(14) + " ".join(("yes" if valid(s, r, u, v) else "-").ljust(7) for s, r in pairs))
