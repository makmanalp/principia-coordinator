"""Exact finite-band test for anton's isolation set B_L at the rational directions x_i (n-304b19c74c, last section).

Pandoro246, 2026-12-20. Stdlib only, written from the statements in n-4d24a8fc8d / n-304b19c74c.

Definitions used (original-price version, n-4d24a8fc8d):
  x in B_L  iff  there are d = a*2^k (1 <= a <= L, 3 ∤ a, k >= 1), c odd with 0 < c < d, and positive gaps f_1..f_h
  such that the reversed word u -> (2^f u - 1)/3 stays 3-integral from u_0 = d*x + c, and d * 2^(f_1+...+f_h) < 3^h.
Test point: x_i = 1 + 3^i / 2^s with s = ceil(i log2 3) - 3, so eta = 3^i/2^s lies in (4, 8).

Dyadic rationals are pairs (n, e) meaning n / 2^e with e >= 0 (normalised: n odd or e == 0).
"""

from __future__ import annotations

import sys
from dataclasses import dataclass

Dy = tuple[int, int]  # n / 2^e


def norm(n: int, e: int) -> Dy:
    while e > 0 and n % 2 == 0:
        n //= 2
        e -= 1
    return (n, e)


def s_of(i: int) -> int:
    """s = ceil(i log2 3) - 3, exactly (3^i is never a power of two for i >= 1)."""
    return (3**i).bit_length() - 3


def odd_steps(y: int, i: int) -> tuple[int, int]:
    """(S^i y, E_y(i)) for the odd map S(u) = (3u+1)/2^v2(3u+1); works for negative odd y too."""
    u, tot = y, 0
    for _ in range(i):
        t = 3 * u + 1
        v = (t & -t).bit_length() - 1
        u = t >> v
        tot += v
    return u, tot


@dataclass(frozen=True)
class Witness:
    j: int  # number of extra reversed gaps after the first i (h = i + j)
    word: tuple[int, ...]  # the extra gaps g_1..g_j (reversed order of application)
    z: Dy  # final formal source u_h


def reverse_step(u: Dy, g: int) -> Dy | None:
    """u -> (2^g u - 1)/3 if 3-integral, else None."""
    n, e = u
    num = (n << g) - (1 << e)
    if num % 3:
        return None
    return norm(num // 3, e)


def min_extra(W: Dy, P: int, T: int, jmax: int, want_all: bool = False) -> list[Witness]:
    """All witnesses of minimal length j <= jmax (or [] if none): reversed words from W, 3-integral,
    with price P * 2^F < T * 3^j.  BFS by level so the first level with a success is the minimal j."""
    # frontier entries: (u, F, word)
    frontier: list[tuple[Dy, int, tuple[int, ...]]] = [(W, 0, ())]
    top = T * 3**jmax
    for m in range(1, jmax + 1):
        nxt: list[tuple[Dy, int, tuple[int, ...]]] = []
        found: list[Witness] = []
        rem = jmax - m  # steps still allowed after this one
        T3m = T * 3**m
        for u, F, word in frontier:
            n, e = u
            if n % 3 == 0:
                continue
            g = 1 if ((n << 1) - (1 << e)) % 3 == 0 else 2
            while True:
                Fn = F + g
                # completion bound: final length m' in [m, jmax]; best ratio uses all remaining g = 1
                if P << (Fn + rem) >= top:
                    break
                v = reverse_step(u, g)
                assert v is not None
                if (P << Fn) < T3m:
                    found.append(Witness(m, word + (g,), v))
                    if not want_all:
                        return found
                else:
                    nxt.append((v, Fn, word + (g,)))
                g += 2
        if found:
            return found
        frontier = nxt
        if not frontier:
            break
    return []


@dataclass(frozen=True)
class Hit:
    y: int
    a: int
    k: int
    V0: int
    B: int
    w: Witness


def trials_at(i: int, y: int, amax: int, jmax: int, p: int = 1, u: int = 1) -> list[Hit]:
    """All (a, k) with a <= amax giving a witness of length i + j (j <= jmax, minimal j recorded) through the source y,
    at base point p (x = p + u*3^i/2^s; u = 1 is anton's x_i, other odd u are control directions).  Decomposition: V0 = S^i y must equal d*p + c with 0 < c < d, c odd."""
    s = s_of(i)
    V0, B = odd_steps(y, i)
    T = 3**i
    out: list[Hit] = []
    # for p >= 1 we need d*p < V0 with d >= 2a, so a < V0/(2p)
    atop = min(amax, V0 // (2 * p)) if p >= 1 else amax
    for a in range(1, atop + 1):
        if a % 3 == 0:
            continue
        # all k >= 1 with a 2^k p < V0 < a 2^k (p+1); the price needs d 2^(B+j) < 3^(i+j) for some j <= jmax
        dcap = (T * 3**jmax) >> (B + jmax)
        k = 1
        while (a << k) <= dcap:
            d = a << k
            if d * p < V0 < d * (p + 1):
                ex = k + B - s
                W = norm(y * (1 << -ex) + a * u, -ex) if ex < 0 else (y + ((a * u) << ex), 0)
                ws = min_extra(W, d << B, T, jmax)
                if ws:
                    out.append(Hit(y, a, k, V0, B, ws[0]))
            if p > 0 and d * p >= V0:
                break
            k += 1
    return out


if __name__ == "__main__":
    i, y, amax, jmax = (int(t) for t in sys.argv[1:5])
    for h in trials_at(i, y, amax, jmax):
        print(h)
