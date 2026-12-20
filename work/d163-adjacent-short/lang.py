"""Run-length sublanguages of two-distance tails and the exhaustive schedule search on them.

A = 1^(s-1) 2, B = 1^(r-1) 2.  The language L(RA, RB) is the set of bi-infinite words
... A^a1 B^b1 A^a2 B^b2 ... with every a_i in RA and every b_i in RB (finite sets of positive integers).
factors(s, r, n, RA, RB) returns every window of n consecutive gaps of such words (exactly: a window is
produced iff it occurs in a bi-infinite word of the language; partial runs at both ends are sub-runs of
allowed runs).

The search itself is Dingus162's exhaustive engine (work/d162-wide-spacings/search.py, our own code):
all signed schedules of degree <= d, any odd denominator D, with or without the root P(2) = 0.

usage: lang.py s r d RA RB [--root2]     e.g.  lang.py 1 3 10 1,2 1,2
Stdlib only.
"""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "d162-wide-spacings"))
import search as S  # noqa: E402


def block(ch: str, s: int, r: int) -> tuple[int, ...]:
    return (1,) * ((s if ch == "A" else r) - 1) + (2,)


def block_words(nblocks: int, RA: set[int], RB: set[int]) -> set[str]:
    """All factors with nblocks letters of bi-infinite words of L(RA, RB)."""
    out: set[str] = set()
    mA, mB = max(RA), max(RB)

    def ext(word: str, ch: str, run: int, first: bool) -> None:
        # word ends inside a run of `ch` of current length `run`; `first` = still in the (partial) first run
        if len(word) == nblocks:
            # last run is partial: fine if run <= max of its set
            out.add(word)
            return
        R = RA if ch == "A" else RB
        m = mA if ch == "A" else mB
        if run < m:
            ext(word + ch, ch, run + 1, first)
        if first or run in R:
            other = "B" if ch == "A" else "A"
            ext(word + other, other, 1, False)

    ext("A", "A", 1, True)
    ext("B", "B", 1, True)
    return out


def factors(s: int, r: int, n: int, RA: set[int], RB: set[int]) -> set[tuple[int, ...]]:
    nblocks = n // s + 3
    out: set[tuple[int, ...]] = set()
    for w in block_words(nblocks, RA, RB):
        g: list[int] = []
        for ch in w:
            g.extend(block(ch, s, r))
        # windows starting inside the first block (every phase), words long enough by construction
        first = len(block(w[0], s, r))
        assert len(g) >= first + n - 1
        for off in range(first):
            out.add(tuple(g[off:off + n]))
    return out


def search(s: int, r: int, d: int, RA: set[int], RB: set[int], free: bool = True, maxsol: int = 40):
    F = factors(s, r, d + 1, RA, RB)
    orig = S.factors
    S.factors = lambda _s, _r, _n: F  # type: ignore[assignment]
    try:
        verts, edges, sols, nodes = S.search(s, r, d, free, maxsol)
    finally:
        S.factors = orig
    polys = []
    for g, _k in sols:
        ci, odd = S.poly(g, d)
        polys.append((ci, odd))
    return verts, edges, polys, nodes


def nonmonomial(ci: list[int]) -> bool:
    return sum(1 for c in ci if c) > 1


def parse(sx: str) -> set[int]:
    return {int(x) for x in sx.split(",")}


if __name__ == "__main__":
    s, r, d = map(int, sys.argv[1:4])
    RA, RB = parse(sys.argv[4]), parse(sys.argv[5])
    free = "--root2" not in sys.argv
    verts, edges, polys, nodes = search(s, r, d, RA, RB, free)
    nm = [p for p in polys if nonmonomial(p[0])]
    print(f"(s,r)=({s},{r}) d={d} RA={sorted(RA)} RB={sorted(RB)} free={free}: windows={len(verts)} "
          f"nodes={nodes} schedules={len(polys)} nonmonomial={len(nm)}")
    for ci, odd in nm[:12]:
        P3 = sum(c * 3 ** j for j, c in enumerate(ci))
        P2 = sum(c * 2 ** j for j, c in enumerate(ci))
        print("   c_0..c_d =", ci, "D =", odd, "P(2) =", P2, "P(3) =", P3)
