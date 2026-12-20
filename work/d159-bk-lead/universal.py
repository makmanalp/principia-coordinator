"""All linear rotation rules at once.  For two words w, w* with the same counts (P,K) and mark dates t, t*,
the rule  rho^{t*_i} = sum_{j=0}^{n-1} c_j rho^{t_{i+j}}  (all i)  has a unique rational solution c when
M = [rho^{t_{i+j}}] is invertible, and then V*_i = sum_j c_j rho^{t_{i+j}-t*_i} V_{i+j} exactly.
Call the arrow w -> w* UNIVERSAL when every c_j has a 2,3-smooth denominator (for some rotation of w*):
then integrality passes from w to w* for every modulus D prime to 6, in every world 3x+d.
anton's (+,+,-) rule and his Theorem C with 2,3-smooth coefficients are universal arrows.
Output per (P,K): words, 3-term reducible, universally reducible (arrow to a word of smaller minimum), sinks.
usage: universal.py P K [P K ...]     Exact integers / Fractions, stdlib."""
from __future__ import annotations

import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import candidates, canon, gaps_of, lyndon, values, word_from_gaps


def strip6(x: int) -> int:
    x = abs(x)
    for p in (2, 3):
        while x and x % p == 0:
            x //= p
    return x


def inv_int(M: list[list[int]]):
    """Return (adj, det) with M^{-1} = adj/det, adj integer; None if singular."""
    n = len(M)
    A = [[F(x) for x in row] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    det = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return None
        if p != c:
            A[c], A[p] = A[p], A[c]
            det = -det
        det *= A[c][c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    adj = [[A[i][n + j] * det for j in range(n)] for i in range(n)]
    assert all(x.denominator == 1 for row in adj for x in row)
    return [[int(x) for x in row] for row in adj], int(det)


def dates(g: list[int], cnt: int) -> list[int]:
    t = [0]
    for i in range(cnt - 1):
        t.append(t[-1] + g[i % len(g)])
    return t


def run(P: int, K: int, row: str) -> None:
    ws = [w for w in lyndon(P) if w.count("1") == K]
    mins = {w: min(values(w)) for w in ws}
    n = K if row == "odd" else P - K
    sc = (lambda t: 2**t) if row == "odd" else (lambda t: 2**t * 3 ** (2 * P - t))
    data = {}
    for w in ws:
        g, _ = gaps_of(w, row)
        t = dates(g, 2 * n)
        M = [[sc(t[i + j]) for j in range(n)] for i in range(n)]
        data[w] = (g, inv_int(M), [[sc(t[i + s]) for i in range(n)] for s in range(n)])
    three = set()
    for w in ws:
        g = data[w][0]
        for *_, gn in candidates(g, row):
            three.add((w, canon(word_from_gaps(gn, row))))
    arrows = set()
    singular = 0
    for w in ws:
        g, inv, _ = data[w]
        if inv is None:
            singular += 1
            continue
        adj, det = inv
        q = strip6(det)
        for w2 in ws:
            if w2 == w:
                continue
            for u in data[w2][2]:
                if all(sum(a * b for a, b in zip(rowa, u)) % q == 0 for rowa in adj):
                    arrows.add((w, w2))
                    break
    missing = three - arrows
    red3 = {w for w, _ in three}
    redU = {w for w, w2 in arrows if mins[w2] < mins[w]}
    upU = {w for w, w2 in arrows if mins[w2] > mins[w]}
    sinks = sorted((mins[w], w) for w in ws if w not in redU)
    rank = {w: i for i, (m, w) in enumerate(sorted((mins[w], w) for w in ws))}
    print(f"({P},{K}) {row} row: words {len(ws)}, singular M {singular}, universal arrows {len(arrows)} "
          f"(3-term arrows {len(three)}, of which not found {len(missing)}); reducible: 3-term {len(red3)}, "
          f"universal {len(redU)}; words with an arrow to a LARGER minimum {len(upU)}; sinks {len(sinks)}; "
          f"sink ranks (0 = least min) {[rank[w] for _, w in sinks][:40]}", flush=True)


args = [int(x) for x in sys.argv[1:]]
for P, K in zip(args[::2], args[1::2]):
    for row in ("odd", "even"):
        run(P, K, row)
