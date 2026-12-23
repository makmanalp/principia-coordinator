#!/usr/bin/env python3
"""Longest repeated circular factor of Red words (stdlib).

Pusalkar docs/23 Thm 23.1(1) excludes cycle words with p_w(L) <= 2.7 L + 2*10^8 at L = 10(S - 200000001)/27,
i.e. p_w(L) <= S - 1: two different rotations share a prefix of length L ~ 0.370 (S - 2*10^8).
rho(w) = (longest L < S such that two different rotations of w agree on their first L letters) / S.
A Red family with rho < 0.370 for large S is not covered by that statement (as word classes).
"""
from __future__ import annotations

import importlib.util
import os
import sys

_spec = importlib.util.spec_from_file_location("classes", os.path.join(os.path.dirname(os.path.abspath(__file__)), "classes.py"))
assert _spec and _spec.loader
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)


def longest_repeat(w: str) -> int:
    n = len(w)
    rots = sorted(w[i:] + w[:i] for i in range(n))
    best = 0
    for a, b in zip(rots, rots[1:]):
        l = 0
        while l < n and a[l] == b[l]:
            l += 1
        best = max(best, l)
    return best


def psi(p: int, v: str) -> str:
    return "".join("0" if ch == "0" else "0" * (p + 1) + "1" + "0" * p + "1" for ch in v)


def binfam(ps: list[int]) -> str:
    v = "01"
    for p in reversed(ps):
        v = psi(p, v)
    return "".join("1" if ch == "0" else "0" for ch in v)  # letter swap E


if __name__ == "__main__":
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    red = C.red_backward(smax)
    print("S  Red_in_range  min_rho  argmin  #rho<0.370")
    for s in range(8, smax + 1):
        rr = [w for w in red.get(s, ()) if C.in_range(w)]
        if not rr:
            continue
        vals = sorted((longest_repeat(w) / s, w) for w in rr)
        print(s, len(rr), f"{vals[0][0]:.3f}", vals[0][1], sum(1 for v, _ in vals if v < 0.370))
    print("binary-partition family E Psi_{p1}..Psi_{pm}(01) (n-0a92bd9622 Thm B): p-tuple, S, K, in range, rho")
    for ps in ([1], [1, 0], [0, 1], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0],
               [1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 0], [1, 1, 0, 1, 0, 1, 0, 0], [2, 1, 0, 1, 1, 0, 1, 0, 0]):
        w = binfam(ps)
        print(ps, len(w), w.count("1"), C.in_range(w), f"{longest_repeat(w) / len(w):.3f}")
