"""Pandoro420: finite check of (1) in n-5f80078fa9 on 3x+1 path data (the derivation needs no cycle):
if p >= 5 divides every a_i = (x_i+1)/2 (i = 1..K) and every nonconstant coefficient of f_w, then
v_p(Delta_h^r u_i) >= r + 1 - c for i >= 1, i + r h <= K - 1, u_i = e_i - 1, h = ord_p(3/2), c = v_p(2^d - 1)."""

from __future__ import annotations

import os
import random
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "p414-lap"))
from lap import odd_path  # noqa: E402
from twotable import interp_coeffs  # noqa: E402


def vp(x: int, p: int) -> int:
    if x == 0:
        return 10**9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def order(a: int, p: int) -> int:
    k, y = 1, a % p
    while y != 1:
        y = y * a % p
        k += 1
    return k


def main(drop_coeff_hyp: bool = False) -> None:
    rnd = random.Random(5)
    tested = tight = viol = nonzero = 0
    for _ in range(200000):
        p = rnd.choice([5, 7, 11, 13, 17, 19, 23, 31, 41, 43])
        x0 = 2 ** rnd.randint(1, 12) * p ** rnd.randint(1, 6) * rnd.randint(1, 99) - 1
        K = rnd.randint(3, 12)
        xs, es = odd_path(x0, 1, K + 1)
        a = [(xs[i] + 1) // 2 for i in range(1, K + 1)]
        if len(set(a)) < K or any(x % p for x in a) or all(e == 1 for e in es[1:K]):
            continue
        As = [sum(es[:i]) for i in range(1, K + 1)]
        w = [Fraction(3 ** (i + 1), 2 ** As[i]) for i in range(K)]
        cs = interp_coeffs(w, a)[1:]
        if not drop_coeff_hyp and any(vp(x.numerator, p) < 1 or x.denominator % p == 0 for x in cs if x != 0):
            continue
        d, h = order(2, p), order(3 * pow(2, -1, p) % p, p)
        c = vp(2**d - 1, p)
        u = {i: es[i] - 1 for i in range(1, K)}
        tested += 1
        for r in range(1, K):
            for i in range(1, K):
                if i + r * h > K - 1:
                    break
                diff = sum((-1) ** (r - k) * __import__("math").comb(r, k) * u[i + k * h] for k in range(r + 1))
                nonzero += diff != 0 and r + 1 - c >= 1
                if vp(diff, p) < r + 1 - c:
                    viol += 1
                    if viol <= 3:
                        print("VIOLATION", p, x0, K, i, r, diff)
                elif r + 1 - c >= 2 and vp(diff, p) == r + 1 - c:
                    tight += 1
    print(f"drop_coeff_hyp={drop_coeff_hyp} paths meeting the hypotheses: {tested}; violations: {viol}; nonzero differences tested: {nonzero}; tight instances with r+1-c >= 2: {tight}")


if __name__ == "__main__":
    main()
    main(drop_coeff_hyp=True)
