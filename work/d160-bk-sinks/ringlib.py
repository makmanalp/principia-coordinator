"""Universal arrows as divisibility in A = Z[1/6][S]/(S^n - rho^P)   (Dingus160, round 2 of the B_k lead).

Odd row : marks = odd inputs,  n = K,     rho = 2,   u_i = 2^{t_i}.
Even row: marks = even inputs, n = P - K, rho = 2/3, u_i = rho^{t_i} (scaled by 3^{2P} to integers).
The mark sequence is extended by u_{i+n} = rho^P u_i; S is the shift (S u)_i = u_{i+1}, so S^n = rho^P.
A linear rotation rule  rho^{t*_i} = sum_j c_j rho^{t_{i+j}}  (c_j in Z[1/6]) is  u* = c(S) u,  i.e.
u* lies in L(w) = Z[1/6][S] u = the Z[1/6]-span of the columns of M(w) = [u_{i+j}].
Test:  adj(M) u* = 0 mod q,  q = 6-free part of det M.  Since L(w) is S-stable and rotations of w* are
S-multiples by units, ONE rotation of w* suffices (checked against all rotations in selftest.py).
Stdlib, exact integers.
"""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "d159-bk-lead"))
from descent import gaps_of, lyndon, values  # noqa: E402  (round-1 code, ours)


def strip6(x: int) -> int:
    x = abs(x)
    if x == 0:
        return 0
    while x % 2 == 0:
        x //= 2
    while x % 3 == 0:
        x //= 3
    return x


def useq(word: str, row: str, cnt: int) -> list[int]:
    """Integer mark sequence u_0..u_{cnt-1} (odd: 2^t; even: 2^t 3^(2P-t))."""
    g, _ = gaps_of(word, row)
    P = len(word)
    t = 0
    out = []
    for i in range(cnt):
        out.append(2**t if row == "odd" else 2**t * 3 ** (2 * P - t))
        t += g[i % len(g)]
    return out


def bareiss_solve(M: list[list[int]]) -> tuple[int, list[int] | None]:
    """Fraction-free Gauss-Jordan.  Returns (d, x) with d = +-det M and M x = d e_0 (x integer)."""
    n = len(M)
    A = [row[:] + [1 if i == 0 else 0] for i, row in enumerate(M)]
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            p = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if p is None:
                return 0, None
            A[k], A[p] = A[p], A[k]
        akk = A[k][k]
        rowk = A[k]
        for i in range(n):
            if i == k:
                continue
            ri = A[i]
            aik = ri[k]
            if i < k:
                ri[i] = ri[i] * akk // prev
            for j in range(k + 1, n + 1):
                ri[j] = (ri[j] * akk - aik * rowk[j]) // prev
            ri[k] = 0
        prev = akk
    d = A[n - 1][n - 1]
    return d, [A[i][n] for i in range(n)]


class Word:
    __slots__ = ("w", "min", "u", "q", "g")

    def __init__(self, w: str, row: str, n: int) -> None:
        self.w = w
        u = useq(w, row, 2 * n)
        M = [[u[i + j] for j in range(n)] for i in range(n)]
        d, x = bareiss_solve(M)
        self.u = u[:n]
        self.q = strip6(d)
        # rows of adj(M) are S-shifts of one vector; we keep adj as "x" plus the generic test below
        self.g = None if x is None else ([v % self.q for v in x] if self.q > 1 else [])


def adj_rows_mod(word: str, row: str, n: int, q: int) -> list[list[int]]:
    """adj(M) mod q by solving M X = d I column by column (slow path, used for the exact test)."""
    u = useq(word, row, 2 * n)
    M = [[u[i + j] for j in range(n)] for i in range(n)]
    cols = []
    d0 = 0
    for c in range(n):
        Mc = [r[:] for r in M]
        # solve M x = d e_c : permute rows so that e_c becomes e_0
        Mc[0], Mc[c] = Mc[c], Mc[0]
        d, x = bareiss_solve(Mc)
        assert x is not None
        if c == 0:
            d0 = d
        sgn = 1 if d == d0 else -1
        assert d == sgn * d0
        cols.append([sgn * v % q for v in x])
    return [[cols[c][i] for c in range(n)] for i in range(n)]


def words(P: int, K: int) -> list[str]:
    return [w for w in lyndon(P) if w.count("1") == K]


def minimum(w: str):
    return min(values(w))
