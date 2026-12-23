"""Pandoro349: joint window bound at the band pair under H <= 2 (part 23's restriction), exact integers.
Fact used (paper): x_i < 2^(h_i+1) Z <= 2^(142.15) < 2*3^90, and the 90 gaps before an odd site fix it mod 2*3^90,
so the K cyclic windows of 90 gaps are pairwise distinct.  A window = (template factor: <= 91 choices) +
(height-change pattern: positions and a height path on {0,1,2} with rises of 1 only).
#windows with <= k changes <= M_k = 91 * sum_{j<=k} C(90,j) * P_j,  P_j = 1^T A^j 1 (A: 0->1, 1->0,2, 2->0,1).
Each change edge lies in exactly 90 windows, so 90 J >= (k+1) (K - M_k)."""
from __future__ import annotations

from math import comb

K = 205632218873398596256
n = 90
A = [[0, 1, 0], [1, 0, 1], [1, 1, 0]]


def paths(j: int) -> int:
    v = [1, 1, 1]
    for _ in range(j):
        v = [sum(A[a][c] * v[c] for c in range(3)) for a in range(3)]
    return sum(v)


best = None
M = 0
for k in range(0, 60):
    M += (n + 1) * comb(n, k) * paths(k)
    if M >= K:
        break
    Jlow = -(-((k + 1) * (K - M)) // n)
    print(f"k={k:2d}  M_k={M:.3e}  J >= {Jlow}  (= K/{K / Jlow:.2f})")
    if best is None or Jlow > best[1]:
        best = (k, Jlow)
print(f"best: k={best[0]}, J >= {best[1]}  vs bin lemma (K-91)/90 = {-(-(K - 91) // 90)} ; ratio {best[1] / ((K - 91) / 90):.2f}")
