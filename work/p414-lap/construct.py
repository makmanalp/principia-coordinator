"""Explicit sec. 3 construction of n-ac9231a7ad, solved exactly over Q, on long rational 3x+c cycles.

For each colour: unknowns c_{kh}; rows = vanishing at z = X - Z_j (computed from the arms, lap.centres);
polynomial 2^{w0} + sum_k 2^{w_k} sum_h c_{kh} u^h L(z)^{k-h}, L = 2v - 3u.
Checks: solution exists and every c_{kh} has odd denominator (2-integral); P(0) = 2^{w0};
P vanishes at the colour's centres; total valuation <= 48 S sqrt(KB).
Broken control (argv 'q1'): one colour (q = 1), separation hypothesis dropped.
"""
from __future__ import annotations

import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(__file__))
from cycles import cycle_from_min  # noqa: E402
from lap import centres, v2  # noqa: E402


def vq(x: Fraction) -> int:
    return v2(x.numerator) - v2(x.denominator) if x else 10**9


def solve(Mx: list[list[Fraction]], rhs: list[Fraction]):
    n = len(Mx)
    A = [r[:] + [b] for r, b in zip(Mx, rhs)]
    for col in range(n):
        piv = next((i for i in range(col, n) if A[i][col] != 0), None)
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        for i in range(n):
            if i != col and A[i][col] != 0:
                f = A[i][col] / A[col][col]
                A[i] = [a - f * b for a, b in zip(A[i], A[col])]
    return [A[i][n] / A[i][i] for i in range(n)]


def run(c, xs, es, q_override=None):
    K = len(xs)
    xx, ee = xs * 2, es * 2
    As = [sum(ee[:j]) for j in range(K + 2)]
    S = As[K]
    B = max([1] + [v2(xx[i] - xx[j]) for i in range(1, K + 1) for j in range(i + 1, K + 1)])
    assert B <= K
    d = math.ceil(math.sqrt(K / B))
    s = d * B
    q = q_override or (2 * B + 3)
    disp = centres(xx, ee, c, K)  # index j-1 -> date j
    dates = list(range(1, K + 1))
    chunks = [dates[i : i + d + 1] for i in range(0, K, d + 1)]
    total, worst_den, colours_multi, minval_offdiag = 0, 0, 0, 10**9
    for col in range(q):
        ch = chunks[col::q]
        if not ch:
            continue
        r = len(ch)
        colours_multi += r > 1
        degs = list(range(d + r, d, -1))  # chronological
        t = {degs[i]: max(As[j] for j in ch[i]) + s + 1 for i in range(r)}
        w = {d + r: 0}
        for k in range(d + r, d + 1, -1):
            w[k - 1] = w[k] + t[k]
        w0 = w[d + 1] + (d + 1) * t[d + 1]
        unk = [(degs[i], h) for i in range(r) for h in range(len(ch[i]))]
        rows, rhs = [], []
        for i in range(r):
            k = degs[i]
            for j in ch[i]:
                u, v = disp[j - 1]
                L = 2 * v - 3 * u
                norm = Fraction(2) ** w[k] * (Fraction(2 ** As[j], 3**j)) ** k
                row = [Fraction(2) ** w[l] * u**h * L ** (l - h) / norm for (l, h) in unk]
                for idx, (l, h) in enumerate(unk):
                    if l != k:
                        minval_offdiag = min(minval_offdiag, vq(row[idx]))
                rows.append(row)
                rhs.append(-(Fraction(2) ** w0) / norm)
        sol = solve(rows, rhs)
        assert sol is not None
        den = max(v2(x.denominator) for x in sol)
        worst_den = max(worst_den, den)
        for i in range(r):
            for j in ch[i]:
                u, v = disp[j - 1]
                L = 2 * v - 3 * u
                val = Fraction(2) ** w0 + sum(Fraction(2) ** w[l] * cc * u**h * L ** (l - h) for (l, h), cc in zip(unk, sol))
                assert val == 0
        total += w0
    return dict(c=c, K=K, S=S, B=B, d=d, s=s, q=q, colours_multi=colours_multi, total_val=total,
                sumA=sum(As[1 : K + 1]), upper=round(48 * S * math.sqrt(K * B)), max_v2_denominator=worst_den,
                min_v_offdiag_after_norm=minval_offdiag)


if __name__ == "__main__":
    random.seed(int(sys.argv[1]))
    q1 = len(sys.argv) > 3 and sys.argv[3] == "q1"
    for K in [int(x) for x in sys.argv[2].split(",")]:
        for _ in range(2):
            while True:
                S = math.ceil(K * math.log2(3)) + random.choice([0, 1])
                cuts = sorted(random.sample(range(1, S), K - 1))
                es = [b - a for a, b in zip([0] + cuts, cuts + [S])]
                c = 2**S - 3**K
                As = [sum(es[:i]) for i in range(K)]
                x0 = sum(3 ** (K - 1 - i) * 2 ** As[i] for i in range(K))
                g = math.gcd(c, x0)
                c //= g
                xs, es2 = cycle_from_min(x0 // g, c, 10 * K)
                m = min(range(len(xs)), key=lambda i: xs[i])
                xs, es2 = xs[m:] + xs[:m], es2[m:] + es2[:m]
                if len(xs) == K and es2[0] == 1:
                    break
            print(run(c, xs, es2, 1 if q1 else None), flush=True)
