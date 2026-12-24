"""Pandoro418: independent replay of the seam exclusion of n-981bf06d26 section 4.

(A) state count: start (E, f) = (-4, (4, 4, 64)) at rank K-2; clocks 3,1,1,3,1,1,3,1;
    E' = (3E + (f0 - 2 f1 + f2)/3) / 2^b, integers only; new letters from {1,4,16}
    (letter 1 only where the rank is < R) with 2^b f'_i / f_i in {2,8,32} and
    3E' == f'_0 - 2 f'_1 + f'_2 mod 2 min(f'_0, 2 f'_1, f'_2).
(B) residues: each row's start Y mod 2^17 (rows 0,1: Y = 4*odd; row 2: Y = 64*odd), run the eight
    steps 2^b Y' = 3Y + F (F = 2^v2(Y), with letter sets and e in {1,3,5}), keep starts whose
    trajectory stays admissible and whose final letter is in {4,16}; then test all triples for
    Y0 - 2 Y1 + Y2 == -12 mod 2^17.
Eligibility of letter 1 by rank: row r at step l sits at rank (l R - 2 + r) mod K, alpha in (.29248,.29249).
"""

from __future__ import annotations

import sys
from fractions import Fraction

CLOCKS = [3, 1, 1, 3, 1, 1, 3, 1]
ALPHA = Fraction(292485, 1000000)


def eligible(step: int, row: int) -> bool:
    """rank (step*R - 2 + row) mod K < R ? (K large; offsets -2..0 are negligible except at 0)."""
    ph = (step * ALPHA) % 1
    # rank = ph*K - 2 + row; eligible iff 0 <= rank < R. ph is far from 0 and from alpha for steps 1..8 except step 1 (ph = alpha)
    if step % 1 == 0 and ph == ALPHA:  # step 1: ranks R-2, R-1, R
        return row < 2
    return ph < ALPHA


def letters(step: int, row: int, wide: bool) -> list[int]:
    if wide:
        return [1, 4, 16]
    return [1, 4, 16] if eligible(step, row) else [4, 16]


def part_a(wide: bool) -> list[int]:
    states = {(-4, (4, 4, 64))}
    counts = []
    for l, b in enumerate(CLOCKS, start=1):
        new = set()
        for E, f in states:
            num = 3 * E + (f[0] - 2 * f[1] + f[2]) // 3
            if num % (1 << b):
                continue
            E2 = num >> b
            for a0 in letters(l, 0, wide):
                for a1 in letters(l, 1, wide):
                    for a2 in letters(l, 2, wide):
                        f2 = (a0, a1, a2)
                        if any(((1 << b) * f2[i]) % f[i] or ((1 << b) * f2[i]) // f[i] not in (2, 8, 32) for i in range(3)):
                            continue
                        mod = 2 * min(f2[0], 2 * f2[1], f2[2])
                        if (3 * E2 - (f2[0] - 2 * f2[1] + f2[2])) % mod:
                            continue
                        new.add((E2, f2))
        states = new
        counts.append(len(states))
    return counts


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def part_b(N: int = 17) -> tuple[list[int], int]:
    mod = 1 << N
    rows = []
    for r in range(3):
        start_v = 6 if r == 2 else 2
        keep = []
        for Y in range(1 << start_v, mod, 1 << (start_v + 1)):
            y, ok, prec = Y, True, N  # y known mod 2^prec
            F = 1 << start_v
            for l, b in enumerate(CLOCKS, start=1):
                t = 3 * y + F
                if t % (1 << b):
                    ok = False
                    break
                y = (t >> b) % (1 << (prec - b))
                prec -= b
                # valuation of y with letter cap 16 (v <= 4); need prec >= 5 to see v exactly, else v >= prec is ambiguous
                if y == 0:
                    v = prec  # at least prec
                else:
                    v = v2(y)
                allowed = letters(l, r, False)
                if l == 8:
                    if v < 2:
                        ok = False
                    break
                cand = [a for a in allowed if (a.bit_length() - 1) == v or (v >= prec and (a.bit_length() - 1) >= prec)]
                cand = [a for a in cand if (1 << b) * a % F == 0 and (1 << b) * a // F in (2, 8, 32)]
                if len(cand) != 1:
                    ok = ok and len(cand) > 1
                    if not cand:
                        ok = False
                        break
                    # ambiguous valuation: would branch; report
                    print(f"ambiguous at row {r} step {l} prec {prec}", file=sys.stderr)
                F = cand[0]
            if ok:
                keep.append(Y)
        rows.append(keep)
    sizes = [len(k) for k in rows]
    s2 = {}
    for y2 in rows[2]:
        s2.setdefault(y2, 0)
    hits = 0
    set2 = set(rows[2])
    for y0 in rows[0]:
        for y1 in rows[1]:
            if (-12 - y0 + 2 * y1) % mod in set2:
                hits += 1
    return sizes, hits


if __name__ == "__main__":
    print("(A) state counts, eligibility by rank:", part_a(False))
    print("(A) state counts, letter 1 allowed everywhere (looser):", part_a(True))
    sizes, hits = part_b()
    print(f"(B) residue list sizes {sizes}, triples {sizes[0]*sizes[1]*sizes[2]}, hits with second difference -12 mod 2^17: {hits}")
