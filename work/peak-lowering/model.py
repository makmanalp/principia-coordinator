"""Independent exact reimplementation of the spike_range_v2 move model (n-34dd21d250).

V0 = 328 + 1152 k.  State V (int).  alpha = 2^T / 3^Q with T = sum(d+q), Q = sum(q).
V % 3 == 2 (A):  A1 d1 q=v3(2V-1): V' = 2^q (2V-1)/3^q
                 A2 d2 same q:    V' = 2 * A1'
                 A3 d3 q=v3(8V-7): V' = 2^q (8V-7)/3^q
                 Adet d4 q0:      V' = 16V-10
V % 3 == 1 (D):  Ddet d2 q0:      V' = 4V-2
                 Dq d4 q=v3(8V-5): V' = 2^(q+1) (8V-5)/3^q
V % 3 == 0: dead.
A word is below when its final V < V0 (search stops at the first such V).
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction


def v3(x: int) -> int:
    q = 0
    while x % 3 == 0:
        x //= 3
        q += 1
    return q


def moves(v: int) -> Iterator[tuple[str, int, int, int]]:
    """Yield (name, d, q, V') for each option at V."""
    r = v % 3
    if r == 2:
        x = 2 * v - 1
        q = v3(x)
        a1 = (x // 3**q) * 2**q
        yield ("A1", 1, q, a1)
        yield ("A2", 2, q, 2 * a1)
        y = 8 * v - 7
        q3 = v3(y)
        yield ("A3", 3, q3, (y // 3**q3) * 2**q3)
        yield ("Adet", 4, 0, 16 * v - 10)
    elif r == 1:
        yield ("Ddet", 2, 0, 4 * v - 2)
        z = 8 * v - 5
        q = v3(z)
        yield ("Dq", 4, q, (z // 3**q) * 2 ** (q + 1))


def replay(k: int, word: list[tuple[str, int]]) -> tuple[list[int], Fraction, Fraction]:
    """Replay a word of (name, q); return V list, peak alpha, final alpha. Asserts validity."""
    v0 = 328 + 1152 * k
    v = v0
    vs = [v]
    t = qq = 0
    peak = Fraction(1)
    for name, qw in word:
        opts = {m[0]: m for m in moves(v)}
        assert name in opts, (name, v % 3)
        _, d, q, nv = opts[name]
        assert q == qw, (name, q, qw)
        t += d + q
        qq += q
        a = Fraction(2**t, 3**qq)
        peak = max(peak, a)
        v = nv
        vs.append(v)
    return vs, peak, Fraction(2**t, 3**qq)
