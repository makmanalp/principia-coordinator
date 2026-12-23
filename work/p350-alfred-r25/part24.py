"""Pandoro350: brief checks of @alfredrossi part 24 (n-d32fe22730), sec. 1-3 counts. Own code from the note text."""
from __future__ import annotations

from fractions import Fraction as Fr

K = 205632218873398596256
S = 325919355854421968365
N, R = 94, 6


def factors(L: int) -> set[tuple[int, ...]]:
    cuts = sorted({(-k * S) % K for k in range(L + 1)})
    return {tuple(((i + 1) * S + c) // K - (i * S + c) // K for i in range(L)) for c in cuts}


def count(q: int) -> int:
    pre: dict[tuple[int, ...], list[list[int]]] = {(): [[1] + [0] * q] + [[0] * (q + 1) for _ in range(R)]}

    def step(tab: list[list[int]], bs: int) -> list[list[int]]:
        new = [[0] * (q + 1) for _ in range(R + 1)]
        for c in range(R + 1):
            row = tab[c]
            ps = [0] * (q + 2)
            for s in range(q + 1):
                ps[s + 1] = ps[s] + row[s]
            for s2 in range(1, q):
                same = row[s2 - bs] if s2 - bs >= 0 else 0
                new[c][s2] += same
                if c + 1 <= R:
                    new[c + 1][s2] += ps[s2] - same
        return new

    def get(p: tuple[int, ...]) -> list[list[int]]:
        if p not in pre:
            pre[p] = step(get(p[:-1]), p[-1])
        return pre[p]

    B = 0
    for jj in range(N):
        for f in factors(jj + 1):
            tab, bj = get(f[:jj]), f[jj]
            for c in range(R + 1):
                for s in range(q):
                    if tab[c][s] and c + (1 if q - s > bj else 0) <= R:
                        B += tab[c][s]
    for f in factors(N):
        tab = get(f)
        for c in range(R + 1):
            for s in range(q):
                B += tab[c][s] << (q - 1 - s)
    return B


for q, claim in ((143, 370427396200483007), (162, 1952312769612133367)):
    b = count(q)
    print(f"q={q}: B={b} claimed={claim} match={b == claim}")
y, t = Fr(1, 146), Fr(15, 16)
A_, D_ = (1 - y) * t + y * t / (1 - t), (1 - y) * t**2 + y * t / (1 - t)
print("A>1>D:", A_ > 1 > D_, " A^5 D^7 < 1:", A_**5 * D_**7 < 1)
print("sec1 exponents < 1 (exact, ^361):", 16**1083 * 146**36 < 15**1083 * 2**361, 149**684 * 146**36 < 146**684 * 2**361)
print("sec2 (21/10)(187/256) < log2 3:", 3**2560 > 2**(21 * 187))
