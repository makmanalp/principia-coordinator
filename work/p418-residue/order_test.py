"""Pandoro418: test the d = 2 structure of n-981bf06d26 sections 3-4 on primitive positive 3x+c cycles
with g = 3, e = 1 at the odd minimum and P < 24m.  For 3x+c the '+1' of the note becomes '+c', so the
note's sign arguments do not transfer: this is a probe of the structure, not a test of the proof.
Clock: R = (S-K)/2, alpha = R/K, rotate so min(i*sigma - A_i) = 0, h_i = floor(i alpha) - (A_i - i)/2,
F_i = 4^(2 - h_i), Y_i = F_i x_i; rank j = i R mod K; extension Y_{j+K} = 4 Y_j.
Report: gcd(R,K), max h, Y increasing in rank (D > 0), convex (E > 0), Y_0 = 16 m.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from functools import reduce

sys.path.insert(0, __import__("os").path.dirname(__file__))
from lemma_cycles import cycle_of  # noqa: E402


def analyse(xs: list[int], es: list[int]) -> dict:
    K, S = len(xs), sum(es)
    R = (S - K) // 2
    sigma = Fraction(S, K)
    A = [0]
    for e in es:
        A.append(A[-1] + e)
    vals = [i * sigma - A[i] for i in range(K)]
    r0 = min(range(K), key=lambda i: vals[i])
    xs = xs[r0:] + xs[:r0]
    es = es[r0:] + es[:r0]
    A = [0]
    for e in es:
        A.append(A[-1] + e)
    h = [(i * R) // K - (A[i] - i) // 2 for i in range(K)]
    out = {"K": K, "gcdRK": math.gcd(R, K), "hmax": max(h), "hmin": min(h)}
    if max(h) > 2 or min(h) < 0 or math.gcd(R, K) != 1:
        return out
    F = [4 ** (2 - hi) for hi in h]
    Yi = [F[i] * xs[i] for i in range(K)]
    Y = [0] * (K + 2)
    for i in range(K):
        Y[(i * R) % K] = Yi[i]
    Y[K], Y[K + 1] = 4 * Y[0], 4 * Y[1]
    D = [(Y[j + 1] - Y[j]) for j in range(K + 1)]
    E = [D[j + 1] - D[j] for j in range(K)]
    out.update(D_pos=all(d > 0 for d in D[:K]), E_pos=all(e > 0 for e in E), Y0_16m=(Y[0] == 16 * min(xs)),
               nD_neg=sum(d <= 0 for d in D[:K]), nE_neg=sum(e <= 0 for e in E))
    return out


def main(cmax: int, xmax: int) -> None:
    rows = []
    for c in range(1, cmax + 1, 2):
        if c % 3 == 0:
            continue
        seen: set[int] = set()
        for s in range(1, xmax, 2):
            r = cycle_of(s, c)
            if r is None:
                continue
            xs, es = r
            if xs[0] in seen or len(xs) < 2 or xs[0] < 0:
                continue
            seen.add(xs[0])
            if reduce(math.gcd, xs, c) != 1:
                continue
            g = reduce(math.gcd, [abs(a - xs[0]) // 2 for a in xs[1:]], 0)
            if g != 3 or es[0] != 1 or max(xs) >= 24 * min(xs):
                continue
            a = analyse(xs, es)
            a.update(c=c, m=min(xs), P=max(xs))
            rows.append(a)
    print(f"c<={cmax}, starts<{xmax}: cycles with g=3, e=1 at min, P<24m: {len(rows)}")
    for a in rows:
        print("  ", a)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
