"""Controls for the block (return) arrows x' = (11x - 13d)/9 on cyclic piece words (CONTROLS rows 40, 45).
3x+5: 23 -> 19 must happen; 187, 347 at (27,17); 3x-1: 5 and 17; W+ Christoffel word; mutants.   usage: controls2.py"""
from __future__ import annotations

import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pieces import PIECES  # noqa: F401  (runs nothing: guarded below)
from descent import canon, values


def christoffel(P: int, K: int) -> str:
    w = ["0"] * P
    for i in range(K):
        w[i * P // K] = "1"
    return "".join(w)


def cycle_word(x0: int, d: int) -> str:
    x, w = x0, ""
    while True:
        w += "1" if x % 2 else "0"
        x = (3 * x + d) // 2 if x % 2 else x // 2
        if x == x0:
            return w


def parses(w: str) -> list[tuple[int, list[str]]]:
    """All (rotation, piece list) with w rotated = concatenation of input pieces."""
    out = []
    for k in range(len(w)):
        r = w[k:] + w[:k]
        stack = [(0, [])]
        while stack:
            pos, acc = stack.pop()
            if pos == len(r):
                out.append((k, acc))
                continue
            for name, (u, _) in PIECES.items():
                if r.startswith(u, pos):
                    stack.append((pos + len(u), acc + [name]))
    return out


def world_cycles(P: int, K: int, d: int) -> dict[str, int]:
    """canonical word -> minimum, for integer cycles of 3x+d with counts (P,K), found by forward iteration."""
    res = {}
    for x0 in range(1, 4000, 2):
        x, seen = x0, []
        for _ in range(400):
            seen.append(x)
            x = (3 * x + d) // 2 if x % 2 else x // 2
            if x in seen:
                cyc = seen[seen.index(x):]
                w = "".join("1" if y % 2 else "0" for y in cyc)
                if len(w) == P and w.count("1") == K:
                    res[canon(w)] = min(cyc)
                break
    return res


for x0, d in ((23, 5), (19, 5), (187, 5), (347, 5), (5, -1), (17, -1)):
    w = cycle_word(x0, d)
    P, K = len(w), w.count("1")
    ps = parses(w)
    line = f"3x{d:+d} cycle of {x0} ({P},{K}) word {w}: piece parsings {len(ps)}"
    cyc = world_cycles(P, K, d)
    for k, acc in ps[:3]:
        w2 = "".join(PIECES[a][1] for a in acc)
        tgt = cyc.get(canon(w2))
        line += f"\n    rotation {k}: {''.join('(' + a + ')' for a in acc)} -> {canon(w2)}: integer cycle of 3x{d:+d} with minimum {tgt}"
    print(line)
# W+ : Christoffel word of (485,306)
w = christoffel(485, 306)
ps = parses(w)
print(f"W+ Christoffel word (485,306): piece parsings {len(ps)}; pieces used: {sorted(set(ps[0][1])) if ps else None}")
if ps:
    k, acc = ps[0]
    r = w[k:] + w[:k]
    w2 = "".join(PIECES[a][1] for a in acc)
    D = 2**485 - 3**306
    v, v2 = values(r), values(w2)
    m, m2 = min(v) * D, min(v2) * D
    print(f"   image is another W+ cycle: integral {m2.denominator == 1}, value law {v2[0] == (11 * v[0] - 13) / 9}, "
          f"log2 min {float(m.numerator.bit_length())} -> {float(m2.numerator.bit_length())} bits, falls {m2 < m}")
# mutants
u, vv = PIECES["13212"]
x = F(7, 3)


def run(word: str, y: F) -> F:
    for c in word:
        y = (3 * y + 1) / 2 if c == "1" else y / 2
    return y


S = lambda y: (11 * y - 13) / 9  # noqa: E731
print("return identity S F_u = F_v S on 13212:", S(run(u, x)) == run(vv, S(x)),
      "| mutant chart (11x-11)/9:", (11 * run(u, x) - 11) / 9 == run(vv, (11 * x - 11) / 9),
      "| mutant output (letters 0,1 swapped):", S(run(u, x)) == run(vv[1] + vv[0] + vv[2:], S(x)))
