"""Search on the sub-language of all concatenations of given blocks over {A,B}.

usage: blocks.py s r d BLOCK,BLOCK[,...] [--free]     e.g.  blocks.py 1 3 8 AB,ABB
A = 1^(s-1) 2, B = 1^(r-1) 2.  Lists every schedule (root 2 by default; --free: any P(2), non-monomials shown).
"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search as S  # noqa: E402


def lang_factors(s: int, r: int, n: int, blocks: list[str]) -> set[tuple[int, ...]]:
    exp = []
    for b in blocks:
        w: list[int] = []
        for ch in b:
            w += [1] * ((s if ch == "A" else r) - 1) + [2]
        exp.append(tuple(w))
    maxlen = max(len(w) for w in exp)
    out: set[tuple[int, ...]] = set()
    stack: list[tuple[int, ...]] = [()]
    while stack:
        w = stack.pop()
        if len(w) >= n + maxlen:
            for off in range(maxlen):
                out.add(w[off:off + n])
            continue
        for blk in exp:
            stack.append(w + blk)
    return out


def run(s: int, r: int, d: int, blocks: list[str], free: bool, maxsol: int = 2000):
    F = lang_factors(s, r, d + 1, blocks)
    orig = S.factors
    S.factors = lambda _s, _r, _n: F  # type: ignore[assignment]
    try:
        return S.search(s, r, d, free, maxsol)
    finally:
        S.factors = orig


if __name__ == "__main__":
    s, r, d = map(int, sys.argv[1:4])
    blocks = sys.argv[4].split(",")
    free = "--free" in sys.argv
    verts, edges, sols, nodes = run(s, r, d, blocks, free)
    shown = []
    for g, _k in sols:
        ci, odd = S.poly(g, d)
        if sum(1 for c in ci if c) > 1:
            shown.append((ci, odd))
    print(f"(s,r)=({s},{r}) d={d} blocks={blocks} free={free}: windows={len(verts)} nodes={nodes} "
          f"solutions={len(sols)} non-monomial={len(shown)}")
    for ci, odd in shown[:10]:
        print("   c_0..c_d =", ci, "D =", odd, "P(2) =", sum(c * 2 ** j for j, c in enumerate(ci)),
              "P(3) =", sum(c * 3 ** j for j, c in enumerate(ci)))
