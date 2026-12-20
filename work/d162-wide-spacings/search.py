"""Exhaustive search for signed schedule visitors with root 2 on two-distance tails.

Source: gap tails that are concatenations of A = 1^(s-1) 2 and B = 1^(r-1) 2 (anton, n-327111da5a,
HLTwoDistances).  A signed schedule of degree d is P(z) = sum_j c_j z^j with
    sum_j c_j 2^(t_{i+j}) = D 2^(w_i),   w strictly increasing.
With P(2) = 0 and u_p = sum_{j>=p} c_j 2^j (p = 1..d) the left side divided by 2^(t_i) is
    V(W) = sum_l 2^(l-1) u_{p_l},
where p_1 < ... < p_m are the positions (1-based) of the gaps equal to 2 in the window
W = (e_i, ..., e_{i+d-1}).  So a visitor is a function u on {1..d} such that every window value is
D times a power of two, 2^(k_W), with  e_i + k_{W'} - k_W >= 1 on every edge W -> W'.

The search is exhaustive: potentials k are confined by shortest-path bounds (difference
constraints on a strongly connected graph), and u is solved exactly over Q.

usage: search.py s r d [--free]     (--free also allows P(2) != 0: extra unknown u_0)
Stdlib only.
"""
from __future__ import annotations

import sys
from collections import deque
from fractions import Fraction
from math import lcm


def factors(s: int, r: int, n: int) -> set[tuple[int, ...]]:
    """All length-n factors of bi-infinite concatenations of A and B."""
    A = (1,) * (s - 1) + (2,)
    B = (1,) * (r - 1) + (2,)
    out: set[tuple[int, ...]] = set()
    stack: list[tuple[int, ...]] = [()]
    while stack:
        w = stack.pop()
        if len(w) >= n + r:
            for off in range(r):
                out.add(w[off:off + n])
            continue
        for blk in (A, B):
            stack.append(w + blk)
    return out


def vec(W: tuple[int, ...], free: bool) -> tuple[Fraction, ...]:
    d = len(W)
    v = [Fraction(0)] * (d + 1)
    l = 0
    for idx, g in enumerate(W):
        if g == 2:
            v[idx + 1] = Fraction(2 ** l)
            l += 1
    v[0] = Fraction(1) if free else Fraction(0)
    return tuple(v)


def is_pow2(x: Fraction) -> int | None:
    if x <= 0:
        return None
    n, m = x.numerator, x.denominator
    if n & (n - 1) or m & (m - 1):
        return None
    return n.bit_length() - m.bit_length()


class Basis:
    """Reduced echelon basis of rows (vector, rhs) over Q."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.rows: dict[int, tuple[list[Fraction], Fraction]] = {}

    def copy(self) -> "Basis":
        b = Basis(self.n)
        b.rows = dict(self.rows)
        return b

    def reduce(self, v: tuple[Fraction, ...]) -> tuple[list[Fraction], Fraction]:
        v = list(v)
        val = Fraction(0)
        for piv in sorted(self.rows):
            c = v[piv]
            if c:
                row, rhs = self.rows[piv]
                for j in range(self.n):
                    if row[j]:
                        v[j] -= c * row[j]
                val += c * rhs
        return v, val

    def add(self, rem: list[Fraction], rhs_rem: Fraction) -> None:
        piv = next(j for j in range(self.n) if rem[j])
        c = rem[piv]
        row = [x / c for x in rem]
        rhs = rhs_rem / c
        for p, (rw, rh) in list(self.rows.items()):
            if rw[piv]:
                f = rw[piv]
                self.rows[p] = ([a - f * b for a, b in zip(rw, row)], rh - f * rhs)
        self.rows[piv] = (row, rhs)

    def solution(self) -> list[Fraction]:
        g = [Fraction(0)] * self.n
        for piv, (_row, rhs) in self.rows.items():
            g[piv] = rhs  # free variables set to 0
        return g


def build(s: int, r: int, d: int):
    F = factors(s, r, d + 1)
    verts = sorted({f[:d] for f in F} | {f[1:] for f in F})
    idx = {W: i for i, W in enumerate(verts)}
    edges = sorted({(idx[f[:d]], idx[f[1:]], f[0]) for f in F})
    return verts, edges


def search(s: int, r: int, d: int, free: bool = False, maxsol: int = 20):
    verts, edges = build(s, r, d)
    n = len(verts)
    out_e: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for a, b, e in edges:
        out_e[a].append((b, e - 1))
    # dist[a][b] = least number of 2-edges on a path a -> b ; then k_b >= k_a - dist[a][b]
    dist: list[list[int]] = []
    for a in range(n):
        dd: list[int | None] = [None] * n
        dd[a] = 0
        dq = deque([a])
        while dq:
            u = dq.popleft()
            for v, wgt in out_e[u]:
                nd = dd[u] + wgt
                if dd[v] is None or nd < dd[v]:
                    dd[v] = nd
                    if wgt == 0:
                        dq.appendleft(v)
                    else:
                        dq.append(v)
        assert all(x is not None for x in dd), "graph not strongly connected"
        dist.append(dd)  # type: ignore[arg-type]
    vecs = [vec(W, free) for W in verts]
    nvar = d + 1
    sols: list[tuple[list[Fraction], dict[int, int]]] = []
    stats = {"nodes": 0}

    def rec(basis: Basis, k: dict[int, int]) -> None:
        stats["nodes"] += 1
        if len(sols) >= maxsol:
            return
        k = dict(k)
        best = None
        for i in range(n):
            if i in k:
                continue
            rem, val = basis.reduce(vecs[i])
            if not any(rem):
                kk = is_pow2(val)
                if kk is None:
                    return
                for j, kj in k.items():
                    if kk < kj - dist[j][i] or kk > kj + dist[i][j]:
                        return
                k[i] = kk
            else:
                lo = max(kj - dist[j][i] for j, kj in k.items()) if k else 0
                hi = min(kj + dist[i][j] for j, kj in k.items()) if k else 0
                if lo > hi:
                    return
                if best is None or hi - lo < best[0]:
                    best = (hi - lo, i, lo, hi, rem, val)
        if best is None:
            for a, b, e in edges:
                if e + k[b] - k[a] < 1:
                    return
            sols.append((basis.solution(), k))
            return
        _, i, lo, hi, rem, val = best
        for kk in range(lo, hi + 1):
            b2 = basis.copy()
            b2.add(rem, Fraction(2) ** kk - val)
            k2 = dict(k)
            k2[i] = kk
            rec(b2, k2)

    rec(Basis(nvar), {})
    return verts, edges, sols, stats["nodes"]


def poly(g: list[Fraction], d: int) -> tuple[list[int], int]:
    """u -> integer coefficients c_0..c_d and the odd part D of the cleared denominator."""
    u = g[:] + [Fraction(0)]
    c = [(u[j] - u[j + 1]) / Fraction(2) ** j for j in range(d + 1)]
    L = 1
    for x in c:
        L = lcm(L, x.denominator)
    ci = [int(x * L) for x in c]
    odd = L
    while odd % 2 == 0:
        odd //= 2
    return ci, odd


def main() -> None:
    s, r, d = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    free = "--free" in sys.argv
    verts, edges, sols, nodes = search(s, r, d, free)
    print(f"(s,r)=({s},{r}) d={d} free={free}: windows={len(verts)} edges={len(edges)} nodes={nodes} solutions={len(sols)}")
    for g, _k in sols:
        ci, odd = poly(g, d)
        P3 = sum(cj * 3 ** j for j, cj in enumerate(ci))
        P2 = sum(cj * 2 ** j for j, cj in enumerate(ci))
        print("  u =", [str(x) for x in g[1:]], "| c_0..c_d =", ci, "| D =", odd, "| P(2) =", P2, "| P(3) =", P3)


if __name__ == "__main__":
    main()
