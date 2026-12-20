"""Exact reverse unit minima above terminals N: cases (A)/(B) under their F caps, and two on one branch.

Depth D = odd steps to N, price L = halvings to N.  Ancestors satisfy 3x+1 = 2^e y (e >= 1), so the excess L - D
never decreases going up: keeping all nodes of excess <= Ecap is exact at every depth whose least unit excess is
<= Ecap (ties included; nonunits are points without ancestors).  F_D = sum_{r=0}^{D} 2^{L_D - L_{D-r}}/3^{r+1}
(through the terminal phase, svenullrich's finite convention).  Collision at D: x a least unit, 4x+3 reaches N in
exactly D odd steps with L_D + 2 halvings.  Branch repeat: two such x1 (depth D1) and x2 (depth D2 < D1) with
S^{D1-D2} x1 = x2.  Computed, stdlib; nothing Lean-checked.

Terminals N = 3^R w - 1 (w even, random of <bits> bits): the last R phases before N are then all digit 1 (the
unique all-ones chain 2^r 3^(R-r) w - 1 is the least unit at depth r <= R, excess 0), so the row above has U
growing forward, as in an escaping row; random N instead start with excess 2-4 and every F is large.

Usage: python3 -I revmin.py <terminals> <bits> <Ecap> <R> [seed]
"""

from __future__ import annotations

import random
import sys
from collections import Counter
from fractions import Fraction

CAP = {"A": Fraction(7, 4), "B": Fraction(29, 24)}


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def S(x: int) -> tuple[int, int]:
    a = 3 * x + 1
    e = v2(a)
    return a >> e, e


def lands(y: int, D: int, N: int) -> int | None:
    h = 0
    for _ in range(D):
        if y == N:
            return None
        y, e = S(y)
        h += e
    return h if y == N else None


def rows(
    N: int, Ecap: int, Dmax: int = 400
) -> tuple[list[int], list[list[int]], list[int], int]:
    level, L, M, T, nodes = {N: 0}, [0], [[N]], [1], 0
    for r in range(Dmax):
        nxt: dict[int, int] = {}
        for y, h in level.items():
            if y % 3 == 0:
                continue
            e = 1 if y % 3 == 2 else 2
            while h + e - (r + 1) <= Ecap:
                nxt[((y << e) - 1) // 3] = h + e
                e += 2
        nodes += len(nxt)
        u = [(h, x) for x, h in nxt.items() if x % 3]
        if not u or nodes > 3_000_000:
            break
        lm = min(h for h, _ in u)
        L.append(lm)
        M.append(sorted(x for h, x in u if h == lm))
        T.append(sum(1 for h in nxt.values() if h == lm))
        level = nxt
    return L, M, T, nodes


def scan(N: int, Ecap: int) -> tuple[list[dict], int, int]:
    L, M, T, nodes = rows(N, Ecap)
    out = []
    for D in range(1, len(L) - 1):
        F = sum(
            (Fraction(2 ** (L[D] - L[D - r]), 3 ** (r + 1)) for r in range(D + 1)),
            Fraction(0),
        )
        inc = L[D + 1] - L[D]
        for x in M[D]:
            if lands(4 * x + 3, D, N) != L[D] + 2:
                continue
            cls = (
                "A"
                if (inc == 3 and x % 9 == 7)
                else "B"
                if (inc == 2 and x % 9 == 4)
                else "other"
            )
            out.append(
                dict(
                    D=D,
                    x=x,
                    cls=cls,
                    F=F,
                    inc=inc,
                    unique=T[D] == 1,
                    under=cls != "other" and F <= CAP[cls],
                )
            )
    return out, len(L) - 2, nodes


def main() -> None:
    n, bits, Ecap = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    R = int(sys.argv[4])
    rng = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 20261220)
    tot: Counter[str] = Counter()
    phases = 0
    pairs = []
    ab: list[tuple[Fraction, str, int, int, int]] = []
    for s in range(n):
        w = (rng.getrandbits(bits) | (1 << (bits - 1))) & ~1
        N = 3**R * w - 1
        cs, depth, nodes = scan(N, Ecap)
        phases += depth
        tot.update(c["cls"] + ("*" if c["under"] else "") for c in cs)
        tot["collisions"] += len(cs)
        ab += [(c["F"], c["cls"], c["D"], c["x"], N) for c in cs if c["cls"] != "other"]
        good = [c for c in cs if c["under"]]
        for c1 in good:
            for c2 in good:
                if c2["D"] < c1["D"]:
                    y = c1["x"]
                    for _ in range(c1["D"] - c2["D"]):
                        y = S(y)[0]
                    if y == c2["x"]:
                        pairs.append((N, c1, c2))
        if good:
            print(
                f"N={N} depth {depth} nodes {nodes}: under-cap "
                + ", ".join(
                    f"{c['cls']} D={c['D']} x={c['x']} F={float(c['F']):.4f} uniq={c['unique']}"
                    for c in good
                ),
                flush=True,
            )
    print(
        f"\nterminals {n}, exact phases {phases}, counts {dict(tot)}  (* = under its F cap)"
    )
    for k in ("A", "B"):
        sub = sorted(t for t in ab if t[1] == k)
        print(
            f"  {k}: {len(sub)}, under cap {sum(t[0] <= CAP[k] for t in sub)}; least F: "
            + "; ".join(
                f"{float(t[0]):.4f} (D={t[2]}, x={t[3]}, N={t[4]})" for t in sub[:3]
            )
        )
    print(f"two under-cap A/B collisions on one branch: {len(pairs)}")
    for N, c1, c2 in pairs[:10]:
        print(
            f"  N={N}: {c1['cls']} D={c1['D']} x={c1['x']} F={c1['F']} ({float(c1['F']):.4f}) -> "
            f"{c2['cls']} D={c2['D']} x={c2['x']} F={c2['F']} ({float(c2['F']):.4f})"
        )


if __name__ == "__main__":
    main()
