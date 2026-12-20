"""Under-cap (A)/(B) collisions with the terminal at their own common hit (svenullrich's recipe), and repeats.

For each odd unit x <= X with x = 4 or 7 mod 9: let m be the lockstep index where S^m x = S^m(4x+3) with exactly two
more halvings on 4x+3 (else skip), Z = S^m x.  Exact reverse unit minima above Z (revmin.rows, excess cap Ecap):
x must be a least unit at depth m, incoming digit d = L_{m+1} - L_m must be 3 (x = 7 mod 9) or 2 (x = 4 mod 9),
and F through Z must be <= 7/4 resp. 29/24.  Then, in the same exact rows, look deeper for a second under-cap
(A)/(B) collision x1 at depth D1 > m with S^{D1-m} x1 = x  (two on one branch).
Computed, stdlib; nothing Lean-checked.  Usage: python3 -I pairs.py <X> <Ecap>
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from revmin import CAP, S, lands, rows  # noqa: E402


def common_hit(x: int, cap: int = 400) -> tuple[int, int] | None:
    u, v, hu, hv = x, 4 * x + 3, 0, 0
    for m in range(cap):
        if u == v:
            return (m, u) if hv == hu + 2 else None
        u, e = S(u)
        hu += e
        v, f = S(v)
        hv += f
    return None


def F_at(L: list[int], D: int) -> Fraction:
    return sum(
        (Fraction(2 ** (L[D] - L[D - r]), 3 ** (r + 1)) for r in range(D + 1)),
        Fraction(0),
    )


def main() -> None:
    X, Ecap = int(sys.argv[1]), int(sys.argv[2])
    stats: Counter[str] = Counter()
    hits = []
    pairs = []
    for x in range(5, X + 1, 2):
        r9 = x % 9
        if r9 not in (4, 7):
            continue
        ch = common_hit(x)
        if ch is None:
            continue
        stats["collision"] += 1
        m, Z = ch
        L, M, T, _ = rows(Z, Ecap, m + 25)
        if len(L) <= m + 1 or x not in M[m]:
            stats["not least" if len(L) > m + 1 else "not exact"] += 1
            continue
        cls = "A" if r9 == 7 else "B"
        inc = L[m + 1] - L[m]
        if inc != (3 if cls == "A" else 2):
            stats[f"{cls} wrong incoming"] += 1
            continue
        F = F_at(L, m)
        stats[f"{cls} min+incoming"] += 1
        if F > CAP[cls]:
            continue
        stats[f"{cls} under cap"] += 1
        hits.append((cls, x, m, Z, F, T[m] == 1))
        for D1 in range(m + 1, len(L) - 1):
            inc1 = L[D1 + 1] - L[D1]
            F1 = F_at(L, D1)
            for x1 in M[D1]:
                c1 = (
                    "A"
                    if (inc1 == 3 and x1 % 9 == 7)
                    else "B"
                    if (inc1 == 2 and x1 % 9 == 4)
                    else None
                )
                if c1 is None or lands(4 * x1 + 3, D1, Z) != L[D1] + 2:
                    continue
                y = x1
                for _ in range(D1 - m):
                    y = S(y)[0]
                tag = "on branch" if y == x else "off branch"
                stats[
                    f"deeper {c1} collision {tag}{' under cap' if F1 <= CAP[c1] else ''}"
                ] += 1
                if y == x:
                    pairs.append((c1, x1, D1, F1, cls, x, m, F, Z))
    print(f"x <= {X}, Ecap {Ecap}: {dict(sorted(stats.items()))}")
    for c in ("A", "B"):
        sub = [h for h in hits if h[0] == c]
        print(
            f"under-cap {c} (terminal at the common hit): {len(sub)}; first: "
            + "; ".join(
                f"x={h[1]} m={h[2]} F={float(h[4]):.4f} uniq={h[5]}" for h in sub[:6]
            )
        )
    print(f"two A/B collisions on one branch (deeper one any F): {len(pairs)}")
    for p in sorted(pairs, key=lambda p: p[3])[:8]:
        print(
            f"  {p[0]} x1={p[1]} D1={p[2]} F1={p[3]} ({float(p[3]):.4f}) -> {p[4]} x={p[5]} m={p[6]} "
            f"F={p[7]} ({float(p[7]):.4f}), Z={p[8]}"
        )


if __name__ == "__main__":
    main()
