"""Pandoro418: recompute Q_n of n-981bf06d26 section 5 from the stated counting rule, and RHS of (4).

Labels 1,2,3 = letters 1,4,16. For a left endpoint phase u = {s alpha}, s = 0..n+1, process phases
{u - t alpha}, t = n..1; low iff < alpha. From pair (a,b) the lower limits are (max(1,a-1), max(1,b-1)) at a
low phase, (max(2,a), max(2,b)) otherwise; every pair up to (3,3) above the limits gets the weight, but among
equal pairs (k,k) only the smallest allowed one. Q_n = max over s of the total weight.
Also a 'tight' variant adding the upper limit label' <= label+1 at a low phase (clock 3, e <= 5).
"""

from __future__ import annotations

from fractions import Fraction


def qn(n: int, alpha: Fraction, tight: bool = False) -> int:
    best = 0
    for s in range(n + 2):
        u = (s * alpha) % 1
        w: dict[tuple[int, int], int] = {(1, 1): 1}
        for t in range(n, 0, -1):
            low = ((u - t * alpha) % 1) < alpha
            nw: dict[tuple[int, int], int] = {}
            for (a, b), c in w.items():
                if low:
                    la, lb = max(1, a - 1), max(1, b - 1)
                    ha, hb = (min(3, a + 1), min(3, b + 1)) if tight else (3, 3)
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
    alpha = Fraction(29248, 100000)
    rows = [(10, 4, 17, 17194111, ".576"), (15, 17, 30, 2972801915281, ".346"),
            (20, 84, 41, 62427926820700683, ".174"), (40, 8000, 65, 407503480527786610226259671, ".323")]
    for lk, G, n, claimed, rhs_claim in rows:
        q = qn(n, alpha)
        qt = qn(n, alpha, tight=True)
        q_hi = qn(n, Fraction(29249, 100000))
        K = 10**lk
        rhs = (n + 1) / K + q * ((n + 2) / K + 1.02 * G / 3**n)
        print(f"logK>={lk} G={G} n={n}: Q_n={q} (claimed {claimed}, match={q == claimed}); at alpha=.29249: {q_hi}; "
              f"tight variant {qt}; RHS(4) at K=10^{lk}: {rhs:.4f} (claimed < {rhs_claim}); 1-alpha > .7075")
