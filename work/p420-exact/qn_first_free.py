"""Pandoro420: Q_n of n-981bf06d26 with the tight upper limit (label' <= label+1 at a low phase) applied
everywhere except at the first letter (previous pair unknown), vs Pandoro418's tight variant and the original rule.
Adapted from work/p418-residue/qn.py (ours)."""

from __future__ import annotations

from fractions import Fraction


def qn(n: int, alpha: Fraction, tight: bool = False, first_free: bool = False) -> int:
    best = 0
    for s in range(n + 2):
        u = (s * alpha) % 1
        w: dict[tuple[int, int], int] = {(1, 1): 1}
        for t in range(n, 0, -1):
            low = ((u - t * alpha) % 1) < alpha
            apply_tight = tight and not (first_free and t == n)
            nw: dict[tuple[int, int], int] = {}
            for (a, b), c in w.items():
                if low:
                    la, lb = max(1, a - 1), max(1, b - 1)
                    ha, hb = (min(3, a + 1), min(3, b + 1)) if apply_tight else (3, 3)
                else:
                    la, lb = max(2, a), max(2, b)
                    ha, hb = 3, 3
                eq_done = False
                for x in range(la, ha + 1):
                    for y in range(lb, hb + 1):
                        if x == y:
                            if eq_done:
                                continue
                            eq_done = True
                        nw[(x, y)] = nw.get((x, y), 0) + c
            w = nw
        best = max(best, sum(w.values()))
    return best


if __name__ == "__main__":
    for alpha in (Fraction(29248, 100000), Fraction(29249, 100000)):
        for n in (17, 30, 41, 65):
            print(f"alpha={float(alpha)} n={n}: original={qn(n, alpha)} tight_all={qn(n, alpha, True)} "
                  f"tight_first_free={qn(n, alpha, True, True)}")
