"""Two uniformity tests for the cylinder pair (A_k, B_l) (Dingus206).

(1) translation: N(t) = #{n in [t, t+X) : n mod 2^k in A, n mod 3^l in B} over ALL t mod 2^k 3^l
    (a Shmerkin-type statement would bound max_t N(t)); compared with a Poisson law of the same mean.
(2) dilation = world transfer: for d prime to 6, the 3x+d cylinder sets are d*A, d*B, so the world-d
    count in [X, 2X) is #{n : n/d mod 2^k in A, n/d mod 3^l in B}.  Planted control: d = 13 has the
    cycle 421 -> 319 -> 485 -> 367 -> 557; d = 1 has nothing at that height.
Run: uv run --with numpy python uniform.py 16 10
"""
from __future__ import annotations

import math
import sys

import numpy as np

import spectrum as sp


def crt_points(a: np.ndarray, b: np.ndarray, n2: int, n3: int) -> np.ndarray:
    u, v = pow(n3, -1, n2), pow(n2, -1, n3)
    big_m = n2 * n3
    ta = (a.astype(object) * (n3 * u)) % big_m
    tb = (b.astype(object) * (n2 * v)) % big_m
    ta = np.array(ta, dtype=np.int64)
    tb = np.array(tb, dtype=np.int64)
    pts = (ta[:, None] + tb[None, :]) % big_m
    return np.sort(pts.ravel())


def main() -> None:
    k, ell = int(sys.argv[1]), int(sys.argv[2])
    n2, n3 = 1 << k, 3**ell
    big_m = n2 * n3
    for win in (-1.0, None):
        sp.WIN = win
        a, b = sp.gen_a(k), sp.gen_b(ell)
        pts = crt_points(a, b, n2, n3)
        x = n2
        ext = np.concatenate([pts, pts[: min(len(pts), 100000)] + big_m])
        cnt = np.searchsorted(ext, pts + x, side="left") - np.arange(len(pts))
        lam = len(pts) * x / big_m
        # N(t) maximised over t is attained with t at a point
        hist = np.bincount(cnt)
        # Poisson prediction for max over len(pts) windows each containing its own left endpoint
        # P(1 + Poisson(lam) >= m) * len(pts) ~ 1
        m = 1
        tail = 1.0
        pm = math.exp(-lam)
        cdf = pm
        j = 0
        while (1 - cdf) * len(pts) > 1 and j < 200:
            j += 1
            pm *= lam / j
            cdf += pm
        print(f"window={'any' if win is None else win}: k={k} l={ell} |A|={len(a)} |B|={len(b)} mean per window {lam:.3f}")
        print(f"  max_t N(t) = {int(cnt.max())}   Poisson would give about {j + 1}   histogram of N at points: {hist.tolist()[:20]}")
    # world control (any window)
    sp.WIN = None
    a, b = sp.gen_a(k), sp.gen_b(ell)
    a_set = np.zeros(n2, dtype=bool)
    a_set[a] = True
    b_set = np.zeros(n3, dtype=bool)
    b_set[b] = True
    for xx in (2**8, 2**10, 2**12):
        row = []
        for d in (1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47):
            n = np.arange(xx + 1, 2 * xx, 2, dtype=np.int64)
            n = n[np.gcd(n, 3) == 1]
            ia = (n * pow(d, -1, n2)) % n2
            ib = np.array([(int(t) * pow(d, -1, n3)) % n3 for t in n], dtype=np.int64)
            row.append((d, int(np.sum(a_set[ia] & b_set[ib]))))
        print(f"  world counts in [{xx}, {2 * xx}) with depth (k,l)=({k},{ell}); random level {len(a) * len(b) * xx / big_m:.3f}: {row}")


main()
