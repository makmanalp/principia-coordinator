"""Linear-algebra helpers shared with universal.py."""
from __future__ import annotations

from fractions import Fraction as F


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
