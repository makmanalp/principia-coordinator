"""Dingus142: exposure weight W(Y) and a scaled sanity check (stdlib, exact integers).

W(Y) = sum over parity words w (length l, k ones) with 2^l <= Y*3^k of 3^-k
     = sum_k 3^-k * C(L_k + 1, k + 1),  L_k = floor(log2(Y*3^k)).
Each word maps exactly one residue class mod 3^(N+k) of the root y into the ball -5 + 3^N Z,
so Haar{y in Z_3 : some word with 2^l <= Y*3^k lands in the ball} <= 3^-N * W(Y).
"""
from __future__ import annotations

import random
from fractions import Fraction
from math import comb, log2


def w_weight(ynum: int, yden: int, kmax: int) -> tuple[Fraction, Fraction]:
    """Return (partial sum over k <= kmax, last term) for Y = ynum/yden."""
    total = Fraction(0)
    term = Fraction(0)
    for k in range(kmax + 1):
        q = ynum * 3**k // yden  # floor(Y*3^k); 2^l <= Y*3^k iff 2^l <= q
        if q < 1:
            term = Fraction(0)
            continue
        big_l = q.bit_length() - 1
        if big_l < k:
            term = Fraction(0)
            continue
        term = Fraction(comb(big_l + 1, k + 1), 3**k)
        total += term
    return total, term


def tree_hit(y: int, n_trits: int, ycap: int, lmax: int) -> bool:
    """Does some backward word (length <= lmax, 2^l <= ycap*3^k) from y reach -5 mod 3^n_trits?"""
    mod = 3**n_trits
    stack = [(y, 0, 0)]
    while stack:
        n, ell, k = stack.pop()
        if 2**ell <= ycap * 3**k and (n + 5) % mod == 0:
            return True
        if ell == lmax:
            continue
        stack.append((2 * n, ell + 1, k))
        if n % 3 == 2:
            stack.append(((2 * n - 1) // 3, ell + 1, k + 1))
    return False


def w_trunc(ycap: int, lmax: int) -> Fraction:
    tot = Fraction(0)
    for ell in range(lmax + 1):
        for k in range(ell + 1):
            if 2**ell <= ycap * 3**k:
                tot += Fraction(comb(ell, k), 3**k)
    return tot


def main() -> None:
    # S46 constants: Y = 3^42 / 2^40 (and 2Y to absorb the product correction)
    for label, num, den in (("Y", 3**42, 2**40), ("2Y", 2 * 3**42, 2**40), ("1", 1, 1), ("1/2^10", 1, 2**10)):
        tot, last = w_weight(num, den, 6000)
        yv = num / den
        print(f"W({label}) = {float(tot):.6e}  W/Y = {float(tot) / yv:.4f}  W/Y^2 = {float(tot) / yv**2:.4e}"
              f"  log2 = {log2(float(tot)):.3f}  last term {float(last):.2e}")
    tot, _ = w_weight(3**42, 2**40, 6000)
    print("S46 one-root exposure bound: log2(3^-42 W(Y)) =", round(log2(float(tot)) - 42 * log2(3), 3))
    for j in (0, 10, 20, 30, 40, 60):  # W at Y/2^j: exposure of an orbit point at height 2^j above the floor
        t, _ = w_weight(3**42, 2**(40 + j), 6000)
        print(f"  height 2^{j}: log2 W = {log2(float(t)):.3f}")
    # scaled sanity check: N = 8 trits, Y = 2^5, words of length <= 26
    rng = random.Random(142)
    n_trits, ycap, lmax, samples = 8, 32, 26, 3000
    hits = 0
    for _ in range(samples):
        y = rng.randrange(10**30, 10**31)
        while y % 3 == 0:
            y = rng.randrange(10**30, 10**31)
        hits += tree_hit(y, n_trits, ycap, lmax)
    bound = w_trunc(ycap, lmax) / 3**n_trits * Fraction(3, 2)  # conditioned on y prime to 3
    print(f"check N={n_trits} Y={ycap} l<={lmax}: hit fraction {hits / samples:.4f}  union bound {float(bound):.4f}")
    # negative control: a multiple of 3 never hits (planted classes L_J, O_J live there)
    print("control 3|y:", any(tree_hit(3 * rng.randrange(10**30, 10**31), n_trits, ycap, lmax) for _ in range(200)))
    # index relation T^3 B(8p) = B(9p)
    def t(n: int) -> int:
        return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
    ok = all(t(t(t(2**63 * 8 * p - 5))) == 2**63 * 9 * p - 5 for p in range(1, 2000))
    print("T^3 B(8p) = B(9p) for p < 2000:", ok)


if __name__ == "__main__":
    main()
