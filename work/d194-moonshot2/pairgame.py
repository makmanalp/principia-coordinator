"""d194: pair game for coalescence of x+f, f in F, on a residue class (exact integers, stdlib).

World (q, d): T(n) = n/2 (n even), (q*n + d)/2 (n odd).  For x = r + 2^i u:  T^i(x + f) = z_f + q^(a_f) * u,
z_f = T^i(r + f), a_f = number of odd steps.  A class "merges" f, g when (z_f, a_f) == (z_g, a_g).
Usage: python3 -I pairgame.py descent|runs|worlds
"""
from __future__ import annotations

import math
import sys


def step(n: int, q: int = 3, d: int = 1) -> int:
    return n // 2 if n % 2 == 0 else (q * n + d) // 2


def extend(forms: list[tuple[int, int]], b: int, q: int = 3, d: int = 1) -> list[tuple[int, int]]:
    """Refine u = b + 2u'."""
    out = []
    for z, a in forms:
        y = z + q**a * b
        out.append((step(y, q, d), a + (y & 1)))
    return out


def choose_bit(f0: tuple[int, int], f1: tuple[int, int]) -> int:
    """The descent strategy for the pair (first, second) in world (3, 1); returns the bit b of u."""
    (z0, a0), (z1, a1) = f0, f1
    if a1 < a0:  # mirror so that second = 3^delta * first + m, delta >= 0
        (z0, a0), (z1, a1) = (z1, a1), (z0, a0)
    delta = a1 - a0
    m = z1 - 3**delta * z0
    if delta == 0 and m < 0:
        z0, z1, m = z1, z0, -m
    if delta == 0:
        want = 0  # E: m even -> m/2; m odd -> (1, (3m+1)/2)
    elif m == 0 or m % 2:
        want = 1  # O: m = 0 -> (delta, (1-3^delta)/2); m odd -> (delta-1, (m-3^(delta-1))/2)
    else:
        want = 0
    return (want - z0) & 1  # parity of first = z0 + 3^a0 * b


def merge_class(offsets: list[int], cap: int = 200000) -> tuple[int, int]:
    """Residue class (r, i) on which all x + f coalesce (merging neighbours left to right)."""
    r, i = 0, 0
    forms = [(f, 0) for f in offsets]
    for j in range(1, len(offsets)):
        while forms[j] != forms[j - 1]:
            b = choose_bit(forms[j - 1], forms[j])
            r += b << i
            i += 1
            forms = extend(forms, b)
            assert i < cap
    return r, i


def check_class(offsets: list[int], r: int, i: int) -> None:
    for u in (0, 1, 2, 7, 12345):
        vals = set()
        for f in offsets:
            y, a = r + (u << i) + f, 0
            for _ in range(i):
                a += y & 1
                y = step(y)
            vals.add((y, a))
        assert len(vals) == 1, (offsets, r, i, u)


def descent(nmax: int) -> None:
    worst = (0.0, 0)
    for n in range(1, nmax + 1):
        r, i = merge_class([0, n])
        check_class([0, n], r, i)
        ratio = i / max(1.0, math.log2(n))
        if n > 8 and ratio > worst[0]:
            worst = (ratio, n)
        # the paper descent: n odd -> (odd(3n+1) - 1)/2 < n
        if n % 2:
            qq = 3 * n + 1
            while qq % 2 == 0:
                qq //= 2
            assert (qq - 1) // 2 < n
    print(f"descent: all offsets 1..{nmax} merge on an explicit class, checked on 5 members each; "
          f"worst depth/log2(n) = {worst[0]:.3f} at n = {worst[1]} (paper bound 4.82 + o(1))")
    for n in (1, 3, 7, 27, 703, 2**71 + 1, 3**200 + 2):
        r, i = merge_class([0, n])
        check_class([0, n], r, i)
        print(f"  n ~ 2^{math.log2(n):.1f}: depth {i}, depth/log2 n = {i / max(1.0, math.log2(n)):.3f}")


def runs(kmax: int) -> None:
    for k in range(2, kmax + 1):
        offs = list(range(k))
        r, i = merge_class(offs)
        check_class(offs, r, i)
        print(f"run of {k} consecutive integers coalescing at step i = {i} on a class mod 2^{i}")
    for offs in ([0, 5, 1000, 10**6 + 3], [0, 2**80, 2**80 + 1]):
        r, i = merge_class(offs)
        check_class(offs, r, i)
        print(f"pattern {[f if f < 10**7 else '2^%.1f' % math.log2(f) for f in offs]}: depth {i}")


def share(q: int, d: int, off: int, depth: int) -> list[float]:
    """Exact share of residues mod 2^t (t <= depth) on which x and x+off are merged."""
    merged = [0.0] * (depth + 1)
    stack = [(0, (0, 0), (off, 0))]
    while stack:
        t, f0, f1 = stack.pop()
        if f0 == f1:
            for s in range(t, depth + 1):
                merged[s] += 2.0**-t
            continue
        if t == depth:
            continue
        for b in (0, 1):
            g0, g1 = extend([f0, f1], b, q, d)
            stack.append((t + 1, g0, g1))
    return merged


def worlds(depth: int) -> None:
    for q, d, off in ((3, 1, 1), (3, 1, 2), (3, 1, 3), (3, -1, 1), (3, 5, 1), (3, 5, 2), (3, 5, 5), (3, 7, 1),
                      (3, 7, 7), (5, 1, 1), (5, 1, 2), (5, 1, 3), (7, 1, 1)):
        m = share(q, d, off, depth)
        print(f"world {q}x{d:+d}, offset {off}: merged share at depth 8/12/16/{depth} = "
              f"{m[8]:.4f} {m[12]:.4f} {m[16]:.4f} {m[depth]:.4f}")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "descent":
        descent(20000)
    elif mode == "runs":
        runs(7)
    else:
        worlds(18)
