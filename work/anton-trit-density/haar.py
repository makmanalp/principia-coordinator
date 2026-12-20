"""Haar-typical comparison: distribution of the truncated conditional mass of B over all depth-i
cylinders (brute force at depth H, independent of the ancestor sweep), and the rank of the cylinder of 1."""

from __future__ import annotations

import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from brute import marks  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--H", type=int, default=15)
    ap.add_argument("--i", type=int, nargs="+", default=[2, 4, 6, 8])
    a = ap.parse_args()
    arr = marks(a.H)
    M = 3**a.H
    print(f"H={a.H}: mu(B_<=H) = {sum(arr) / M:.6f} (= average over cylinders at every depth)")
    print("i | mean | frac cylinders with mass 0 | frac = 1 | median | mass at 1 | rank of 1 (frac of cylinders with mass <= mass at 1)")
    for i in a.i:
        mod = 3**i
        n = M // mod
        vals = [sum(arr[r::mod]) / n for r in range(mod)]
        s = sorted(vals)
        v1 = vals[1 % mod]
        le = sum(1 for v in vals if v <= v1) / mod
        print(f"{i} | {sum(vals) / mod:.4f} | {sum(1 for v in vals if v == 0) / mod:.4f} | {sum(1 for v in vals if v == 1) / mod:.4f} | {s[mod // 2]:.4f} | {v1:.6f} | {le:.4f}")


if __name__ == "__main__":
    main()
