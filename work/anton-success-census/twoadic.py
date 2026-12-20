"""2-adic model: does a growing input X force the companion Y = A X + B (anton's chart) to grow?

Every input parity sequence b_0 b_1 ... is the parity vector of exactly one 2-adic X. Start from anton's
chart A = 1/3, B = -2/3 (3x+1; X = T^2 x, Y = T y, y = (x-1)/2). Output c = (A b + B) mod 2, then
A' = 3^(c-b) A, B' = (3^c B + c - A' b)/2, exactly in rationals with odd denominators.
Inputs: (i) iid bits with P(1) = rho; (ii) greedy adversary: b = 1 whenever B is odd (then c = 0),
otherwise b = 1 with probability q. Reports the input and output ones-densities, the chart exponent
D = J_Y - J_X, and whether the companion's group condition 2^T (Y_T + 65) <= 3^{J_Y} (Y_0 + 65)
can be evaluated: here Y_T is a 2-adic number, so we report only the real drift log(3^{J_Y}/2^T).
Run: python3 -I twoadic.py [steps=3000] [trials=20] [seed=1]
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction


def run(bits_fn, steps: int) -> tuple[int, int, int]:  # type: ignore[no-untyped-def]
    a = Fraction(1, 3)
    b = Fraction(-2, 3)
    jx = jy = 0
    dmin = 0
    for t in range(steps):
        beta = b.numerator & 1  # denominators are odd
        bit = bits_fn(t, beta)
        c = (bit + beta) & 1  # A odd, so c = b xor (B mod 2)
        assert c == ((a.numerator * bit * b.denominator + b.numerator * a.denominator) & 1)
        a = a * Fraction(3) ** (c - bit)
        b = (3**c * b + c - a * bit) / 2
        jx += bit
        jy += c
        dmin = min(dmin, jy - jx)
    return jx, jy, dmin


def main() -> None:
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    th = math.log(2) / math.log(3)
    print(f"steps {steps}, trials {trials}; growth threshold log_3 2 = {th:.4f}")
    for rho in (0.5, 0.64, 0.7, 0.8, 0.9):
        res = [run(lambda t, beta: int(rng.random() < rho), steps) for _ in range(trials)]
        dx = sum(r[0] for r in res) / trials / steps
        dy = sum(r[1] for r in res) / trials / steps
        grow = sum(1 for r in res if r[1] / steps > th)
        print(f"  iid rho={rho:.2f}: input density {dx:.4f}, companion density {dy:.4f}, companion grows in {grow}/{trials}, min D {min(r[2] for r in res)}")
    for q in (0.0, 0.3, 0.6, 0.9):
        res = [run(lambda t, beta: 1 if beta else int(rng.random() < q), steps) for _ in range(trials)]
        dx = sum(r[0] for r in res) / trials / steps
        dy = sum(r[1] for r in res) / trials / steps
        grow = sum(1 for r in res if r[1] / steps > th)
        print(f"  adversary q={q:.1f}: input density {dx:.4f}, companion density {dy:.4f}, companion grows in {grow}/{trials}")


if __name__ == "__main__":
    main()
