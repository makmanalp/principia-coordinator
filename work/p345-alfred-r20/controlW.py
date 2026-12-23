"""Pandoro345: dense replica for the section-4 merge cap W (part 20), worlds 3x+d.

Small starts so that trajectories really merge. Allowed times: r_j = 3^j/2^{s_j} in [1/R, R]
(j != pinned end), s_M pinned. Brute force: every odd x0 < Xmax with gcd(x0,d)=1 and allowed
times; multiplicity of each value x_M. The note's W (residues mod 3^n per block, max over
residues, sum of incoming bounds) must be >= the true maximal multiplicity. Mutants must fail:
M5 min in place of max; M6 residues mod 3^(n+1) (finer than the gaps determine).
Run: python3 -I controlW.py
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from control20 import stepd  # noqa: E402


def W(AL: dict[int, list[int]], cuts: list[int], d: int, extra: int = 0, use_min: bool = False) -> dict[int, int]:
    from control20 import tuples
    Wc = {0: 1}
    for a, b in zip(cuts, cuts[1:]):
        n = b - a
        M = 3 ** (n + extra)
        table: dict[tuple[int, int], int] = {}
        for sa, wa in Wc.items():
            for tp in tuples(a, b, sa, AL):
                c = sum(3 ** (b - 1 - (a + i)) * 2 ** (tp[i] - sa) for i in range(n))
                # residue of x_b: exact only mod 3^n; for the mutant extra>0 use the x_a=0 representative
                R = (d * c * pow(2, -(tp[-1] - sa), M)) % M
                table[(tp[-1], R)] = table.get((tp[-1], R), 0) + wa
        nw: dict[int, int] = {}
        for (u, _), v in table.items():
            if u not in nw:
                nw[u] = v
            else:
                nw[u] = min(nw[u], v) if use_min else max(nw[u], v)
        Wc = nw
    return Wc


def run(d: int, M: int, R: int, cuts: list[int], Xmax: int) -> tuple[bool, bool, bool]:
    AL = {0: [0]}
    for j in range(1, M + 1):
        AL[j] = [s for s in range(0, 4 * M + 8) if F(1, R) <= F(3**j, 2**s) <= R]
    mult: dict[tuple[int, int], int] = {}
    for x0 in range(1, Xmax, 2):
        if math.gcd(x0, d) != 1:
            continue
        x, s, ok = x0, 0, True
        for j in range(1, M + 1):
            x, e = stepd(x, d)
            s += e
            if s not in AL[j]:
                ok = False
                break
        if ok:
            mult[(x, s)] = mult.get((x, s), 0) + 1
    Wn, W5, W6 = W(AL, cuts, d), W(AL, cuts, d, use_min=True), W(AL, cuts, d, extra=1)
    ok = m5 = m6 = True
    worst = {}
    for (x, s), m in mult.items():
        worst[s] = max(worst.get(s, 0), m)
    for s, m in sorted(worst.items()):
        ok &= Wn.get(s, 0) >= m
        m5 &= W5.get(s, 0) >= m
        m6 &= W6.get(s, 0) >= m
    rows = [(s, worst[s], Wn.get(s, 0)) for s in sorted(worst)]
    print(f"3x+{d} M={M} R={R} cuts={cuts} x0<{Xmax}: (s_M, true max mult, W) = {rows}")
    print(f"   note W >= truth everywhere: {ok}; M5 (min) holds: {m5}; M6 (mod 3^(n+1)) holds: {m6}")
    return ok, m5, m6


res = []
for d in (1, 5, 7, -1):
    res.append(run(d, 8, 8, [0, 3, 6, 8], 2**18))
    res.append(run(d, 10, 4, [0, 4, 7, 10], 2**18))
print(f"ALL: note holds={all(r[0] for r in res)}; M5 fails somewhere={not all(r[1] for r in res)}; M6 fails somewhere={not all(r[2] for r in res)}")
