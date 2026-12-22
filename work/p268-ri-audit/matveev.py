"""Section 5 of n-2c042a003c: the Matveev constant and the rational neighbours of log2 3.  Pandoro268, 21 Dec 2026.

Statement used (read in BMS arXiv math/0403046 v1, Theorem 9.4, p. 16; library key arxiv-math-0403046):
L real of degree D, Lambda = prod alpha_j^{b_j} - 1 != 0, B >= max|b_j|, A_j >= max(D h(alpha_j), |log alpha_j|, 0.16):
    log|Lambda| > -1.4 * 30^(n+3) * n^4.5 * D^2 (1 + log D)(1 + log B) A_1 ... A_n.
Here L = Q, D = 1, n = 2, alpha = (2, 3), b = (-S, K), A = (ln 2, ln 3), B = S, Lambda = -delta.

Checks (Decimal at 60 digits; Decimal.ln is correctly rounded, so margins >> 1e-50 are safe):
  M1  h'(2) = ln 2, h'(3) = ln 3 (h(p) = ln p for a prime p; both exceed 0.16)
  M2  C := 1.4 * 30^5 * 2^4.5 * ln 3  and  C < 2e9;  ln S <= log2 S so (1 + ln S) <= (1 + log2 S)
  M3  S >= 2^50: 3 log2 S + 2 C (1 + log2 S) < 5e9 (1 + log2 S) < S/10 at S = 2^50 (and (1+log2 S)/S decreases)
  M4  c/d < log2 3 < a/b - 2^-110, ad - bc = 1, b + d > 2^50 (the S < 2^50 branch); then delta > 2^-112
  M5  negative control: a mutated neighbour (a+1)/b must fail M4's determinant / bracket test
"""

from __future__ import annotations

from decimal import Decimal, getcontext

getcontext().prec = 60


def main() -> None:
    ln2, ln3 = Decimal(2).ln(), Decimal(3).ln()
    g = ln3 / ln2
    print(f"M1 h'(2) = max(ln2, ln2, 0.16) = {ln2:.6f}; h'(3) = {ln3:.6f}")
    C = Decimal("1.4") * Decimal(30) ** 5 * Decimal(2) ** Decimal("4.5") * ln3
    print(
        f"M2 C = 1.4*30^5*2^4.5*ln3 = {C:.6E}  (< 2e9: {C < Decimal(2) * 10**9}); 2^4.5 = {Decimal(2) ** Decimal('4.5'):.5f}"
    )
    S = Decimal(2) ** 50
    l2S = Decimal(50)
    rhs8 = 3 * l2S + 2 * C * (1 + l2S)
    print(
        f"M3 at S=2^50: rhs(8) <= {rhs8:.4E} < 5e9*(1+50) = {5 * 10**9 * 51:.4E} < S/10 = {S / 10:.4E}: {rhs8 < 5 * 10**9 * 51 < S / 10}"
    )
    a, b = 9115015689657667, 5750934602875680
    c, d = 766512153894657, 483615324366283
    lo, hi = Decimal(c) / Decimal(d), Decimal(a) / Decimal(b) - Decimal(2) ** -110
    print(
        f"M4 ad-bc = {a * d - b * c}; b+d > 2^50: {b + d > 2**50}; c/d < g: {lo < g}; g < a/b - 2^-110: {g < hi}"
    )
    print(
        f"   a/b - g = {Decimal(a) / Decimal(b) - g:.4E}; g - c/d = {g - lo:.4E}; 2^-110 = {Decimal(2) ** -110:.4E}"
    )
    x = Decimal(2) ** -110
    delta_min = 1 - Decimal(2) ** (-x)
    print(
        f"   delta >= 1 - 2^(-2^-110) = {delta_min:.4E} > 2^-112 = {Decimal(2) ** -112:.4E}: {delta_min > Decimal(2) ** -112}"
    )
    print(
        f"   S/10 < 3*50 + 2*112 = {3 * 50 + 2 * 112}, so S < 3740 and K < S/log2(3) < 2360 <= 4096"
    )
    a2 = a + 1
    print(
        f"M5 mutated a+1: ad-bc = {a2 * d - b * c} (must be != 1): {a2 * d - b * c != 1}"
    )


if __name__ == "__main__":
    main()
