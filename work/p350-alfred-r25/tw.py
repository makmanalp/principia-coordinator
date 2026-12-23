"""Pandoro350: the three-window (second-difference) test of part 25 in 3x+d form, plus helpers.

World d: odd x_{i+1} 2^{e_i} = 3 x_i + d. Lap of K odd sites, S steps, gcd(S,K)=1, phase theta=0.
h_i = floor(i S/K) - t_i + C (min 0), u_i = (i S mod K)/K, z_i = x_i 2^{-h_i-u_i}.
Mbound_d = d * K (3/4 + 1/(4K)) / (3 (1 - e^{-Lam}))  (part 25 sec. 1, d-scaled; valid for any d > 0).
Test at ranks r, r+a, r+2a (common h), window n, Q_n = 2*3^n:
  pos:  (b-1)^2 > (1+b^2)(1-e^{-Lam}),  b = 2^{a/K};
  B_d = 2^{h+u} Mbound_d ((b-1)^2 + 2b(1-e^{-Lam}));
  if pos and B_d < Q_n then E = X0-2X1+X2 equals R* = (R0-2R1+R2) mod Q_n, so R* in (0, B_d).
"""
from __future__ import annotations

from decimal import Decimal as D, getcontext
from math import gcd

getcontext().prec = 80
LN2, LN3 = D(2).ln(), D(3).ln()


class Lap:
    def __init__(self, gaps: list[int], d: int = 1) -> None:
        K, S = len(gaps), sum(gaps)
        assert gcd(S, K) == 1
        self.K, self.S, self.d, self.gaps = K, S, d, gaps
        t = [0]
        for e in gaps[:-1]:
            t.append(t[-1] + e)
        hh = [(i * S) // K - t[i] for i in range(K)]
        m = min(hh)
        self.h = [v - m for v in hh]
        self.lam = S * LN2 - K * LN3
        self.lq = 1 - (-self.lam).exp()
        self.Mb = D(d) * K * (D(3) / 4 + D(1) / (4 * K)) / (3 * self.lq)
        self.pos_of_rank = [0] * K
        for i in range(K):
            self.pos_of_rank[i * S % K] = i

    def residues(self, N: int) -> list[int]:
        """x_i mod 3^N from the N gaps preceding site i (cyclic), world d."""
        K, m = self.K, 3**N
        inv = {e: pow(2, -e, m) for e in set(self.gaps)}
        out = []
        for i in range(K):
            v = 0
            for k in range(N, 0, -1):
                e = self.gaps[(i - k) % K]
                v = (3 * v + self.d) * inv[e] % m
            out.append(v)
        return out

    def cap(self, i: int) -> D:
        return D(2) ** (self.h[i] + D(i * self.S % self.K) / self.K) * self.Mb

    def bound(self, r: int, a: int, hcom: int, dscale: int | None = None) -> tuple[bool, D]:
        K = self.K
        b = (D(a) / K * LN2).exp()
        pos = (b - 1) ** 2 > (1 + b * b) * self.lq
        Mb = self.Mb if dscale is None else self.Mb / self.d * dscale
        B = D(2) ** (hcom + D(r) / K) * Mb * ((b - 1) ** 2 + 2 * b * self.lq)
        return pos, B


def oddlift(v: int, n: int) -> int:
    m = 3**n
    v %= m
    return v if v % 2 else v + m


def triples(L: Lap):
    K = L.K
    for r in range(K):
        i0 = L.pos_of_rank[r]
        for a in range(1, (K - 1 - r) // 2 + 1):
            i1, i2 = L.pos_of_rank[r + a], L.pos_of_rank[r + 2 * a]
            if L.h[i0] == L.h[i1] == L.h[i2]:
                yield r, a, (i0, i1, i2)
