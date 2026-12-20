"""Search restricted to the factors of a few bi-infinite words  base^inf mid base^inf.

usage: sub.py s r d  WORD [WORD ...]    WORD like  A:B:A  (base A, middle B) or B:AA:B ; blocks over {A,B}
Finds visitors that only need to work on those source words (smallest killing patterns).
"""
from __future__ import annotations

import sys
from fractions import Fraction

import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search as S  # noqa: E402


def expand(word: str, s: int, r: int) -> tuple[int, ...]:
    out: list[int] = []
    for ch in word:
        out += [1] * ((s if ch == "A" else r) - 1) + [2]
    return tuple(out)


def run(s: int, r: int, d: int, words: list[str], free: bool = False, quiet: bool = False):
    F: set[tuple[int, ...]] = set()
    for w in words:
        base, mid, base2 = w.split(":")
        b1, m, b2 = expand(base, s, r), expand(mid, s, r), expand(base2, s, r)
        reps1 = (d + 1) // len(b1) + 2
        reps2 = (d + 1) // len(b2) + 2
        full = b1 * reps1 + m + b2 * reps2
        for i in range(len(full) - d):
            F.add(full[i:i + d + 1])
    orig = S.factors
    S.factors = lambda _s, _r, _n: F  # type: ignore[assignment]
    try:
        verts, edges, sols, nodes = S.search(s, r, d, free)
    finally:
        S.factors = orig
    if not quiet:
        print(f"(s,r)=({s},{r}) d={d} words={words}: windows={len(verts)} nodes={nodes} solutions={len(sols)}")
        for g, _k in sols[:6]:
            ci, odd = S.poly(g, d)
            print("   u =", [str(x) for x in g[1:]], "c =", ci, "D =", odd,
                  "P(3) =", sum(c * 3 ** j for j, c in enumerate(ci)))
    return sols


if __name__ == "__main__":
    s, r, d = map(int, sys.argv[1:4])
    run(s, r, d, [a for a in sys.argv[4:] if not a.startswith("--")], "--free" in sys.argv)
