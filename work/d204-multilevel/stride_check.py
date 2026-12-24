"""Stride lemma and the refined counts (Dingus204, part m-9ac76e33aaf3).  stdlib: python3 -I stride_check.py [DMAX] [XMAX]

Notation: K odd states x_i with gaps e_i (2^(e_i) x_(i+1) = 3 x_i + d), S = sum e_i.
For a unit u mod K:  E_u(j) = e_(u*j mod K),  C_u = {j : E_u(j) != E_u(j-1)},  v = u^(-1) mod K.
 (S1) words (every level function at small K, sampled at K <= 40), s = S mod K, rank order = stride u = S^(-1):
        Tc = T + [W > 0],  Vc = V + W;
        p(m)  <= Tc*m + Vc                       (parity windows)
        qe(l) <= |C_u + s*{1..l}| <= Tc*(l+1)    (gap lists (e_(i-1),...,e_(i-l)))
 (S2) real cycles of 3x+d, every unit u mod K, l = least l with 3^l > max x_i:
        K <= |C_u + v*{1..l}|  <= |C_u| * l ;
      and, when gcd(S,K) = 1, for every start and its level function:  K <= Tc*(l+1).
 (S3) edit form on the same cycles (floats): for H' = a constant level,
        log2 K <= log2(l_Y + 1) + l_Y*(h2(rho) + rho*log2(L-1)),  3^l_Y > max 2^(L-1-h_i) x_i, rho = share of ranks off H'.
 Controls: (N3) l-1 for l in (S2);  (N4) Tc*l for Tc*(l+1) in (S1).
"""
from __future__ import annotations

import itertools
import os
import random
import sys
from math import gcd, log2

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from count_check import few_change_H, h_from_H, pcount, rank_levels, stats, word
from cycles_check import analyse, cycles_of


def elists(e: list[int], l: int) -> int:
    K = len(e)
    return len({tuple(e[(i - k) % K] for k in range(1, l + 1)) for i in range(K)})


def stride_set(e: list[int], u: int, l: int) -> tuple[int, int]:
    """(|C_u|, |C_u + v{1..l}|)."""
    K = len(e)
    v = pow(u, -1, K)
    C = [j for j in range(K) if e[u * j % K] != e[u * (j - 1) % K]]
    return len(C), len({(c + v * k) % K for c in C for k in range(1, l + 1)})


def h2(r: float) -> float:
    return 0.0 if r <= 0 or r >= 1 else -r * log2(r) - (1 - r) * log2(1 - r)


def s1() -> None:
    rng = random.Random(2046)
    nwords = ntests = 0
    n4 = None
    eq_p = eq_q = 0

    def one(K: int, S: int, h: list[int]) -> None:
        nonlocal nwords, ntests, n4, eq_p, eq_q
        nwords += 1
        H = rank_levels(K, S, h)
        T, V, W = stats(H)
        Tc, Vc = T + (1 if W else 0), V + W
        w = word(K, S, h)
        b = [(i + 1) * S // K - i * S // K for i in range(K)]
        e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
        u = pow(S, -1, K)
        for m in range(1, S + 1):
            p = pcount(w, m)
            ntests += 1
            assert p <= max(1, Tc * m + Vc), ("p", K, S, h, m, p)
            eq_p += p == Tc * m + Vc
            if p == S:
                break
        for l in range(1, K + 1):
            q = elists(e, l)
            c, cs = stride_set(e, u, l)
            ntests += 1
            assert q <= max(1, cs) and cs <= Tc * (l + 1), ("q", K, S, h, l, q, cs, Tc)
            eq_q += q == Tc * (l + 1)
            if n4 is None and q > Tc * l:
                n4 = (K, S, tuple(h), l, q, Tc * l)
            if q == K:
                break

    for K in range(2, 8):
        for S in range(K + 1, 3 * K):
            if gcd(K, S) == 1:
                for L in (2, 3):
                    for h in itertools.product(range(L), repeat=K):
                        one(K, S, list(h))
    for K in range(8, 41):
        for S in range(K + 1, 2 * K):
            if gcd(K, S) != 1 or not (15 * K < 10 * S < 17 * K):
                continue
            for L in (2, 3, 4):
                for c in range(1, K, max(1, K // 6)):
                    for l1 in range(L):
                        for l2 in range(L):
                            if l1 != l2:
                                one(K, S, h_from_H(K, S, [l1] * c + [l2] * (K - c)))
                for _ in range(4):
                    one(K, S, h_from_H(K, S, few_change_H(K, L, rng.randrange(2, max(3, K // 2)), rng)))
                one(K, S, [rng.randrange(L) for _ in range(K)])
    print(f"S1 words {nwords}, tests {ntests}, violations 0; equality p = Tc*m+Vc: {eq_p}, qe = Tc*(l+1): {eq_q}")
    print("N4 control (Tc*l in place of Tc*(l+1)) rejected at K,S,h,l,qe,bound:", n4)
    assert n4 is not None


def s2(dmax: int, xmax: int) -> None:
    ncyc = ntests = nrank = 0
    best_u = (0.0,)
    best_r = (0.0,)
    n3 = None
    s3tests = 0
    s3min = None
    for d in range(1, dmax + 1, 2):
        if d % 3 == 0:
            continue
        for cyc in cycles_of(d, xmax):
            K = len(cyc)
            if K < 3:
                continue
            xs = [x for x, _ in cyc]
            e = [ee for _, ee in cyc]
            S = sum(e)
            ncyc += 1
            l = 0
            while 3 ** l <= max(xs):
                l += 1
            assert elists(e, l) == K
            for u in range(1, K):
                if gcd(u, K) != 1:
                    continue
                c, cs = stride_set(e, u, l)
                ntests += 1
                assert K <= cs <= c * l, ("S2", d, xs[0], K, u, l, c, cs)
                if K / cs > best_u[0]:
                    best_u = (K / cs, d, xs[0], K, S, u, l, c, cs)
                if n3 is None and l > 1:
                    c1, cs1 = stride_set(e, u, l - 1)
                    if K > cs1:
                        n3 = (d, xs[0], K, S, u, l - 1, cs1, max(xs))
            if gcd(S, K) == 1:
                for r in range(K):
                    K, S, xr, er, h, L, T, V, W = analyse(cyc, r)
                    Tc = T + (1 if W else 0)
                    nrank += 1
                    assert K <= Tc * (l + 1), ("rank", d, xr[0], K, S, L, T, W, l)
                    if K / (Tc * (l + 1)) > best_r[0]:
                        best_r = (K / (Tc * (l + 1)), d, xr[0], K, S, L, T, W, l)
                    if L >= 2:
                        Ymax = max(2 ** (L - 1 - h[i]) * xr[i] for i in range(K))
                        lY = 0
                        while 3 ** lY <= Ymax:
                            lY += 1
                        for lev in range(L):
                            rho = sum(1 for v in h if v != lev) / K
                            rhs = log2(lY + 1) + lY * (h2(rho) + rho * log2(L - 1))
                            s3tests += 1
                            gap = rhs - log2(K)
                            assert gap >= -1e-9, ("S3", d, xr[0], K, S, L, lev, rho, lY)
                            if s3min is None or gap < s3min[0]:
                                s3min = (gap, d, xr[0], K, S, L, lev, rho, lY)
    print(f"S2 d <= {dmax}, seeds <= {xmax}: cycles with K >= 3: {ncyc}; (cycle, unit u) tests {ntests}; "
          f"(cycle, start) rank-order tests {nrank}; violations 0")
    print("   tightest K/|C_u + v{1..l}|: ratio,d,x0,K,S,u,l,|C_u|,|sumset| =", best_u)
    print("   tightest K/(Tc*(l+1)) in rank order: ratio,d,x0,K,S,L,T,W,l =", best_r)
    print("N3 control (l-1 in place of l) rejected at d,x0,K,S,u,l-1,|sumset|,max x:", n3)
    print(f"S3 edit form: tests {s3tests}, violations 0; least slack (bits),d,x0,K,S,L,level,rho,l_Y = {s3min}")
    assert n3 is not None


if __name__ == "__main__":
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 1999
    xmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    s2(dmax, xmax)
    s1()
