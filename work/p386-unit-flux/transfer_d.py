"""Odd-residue transfer operator for T_d (stdlib, exact rationals).

Word w = (e_1..e_n), e_i >= 1, sum s.  Forward: odd step x -> (3x+d)/2, then e_i - 1 halvings.
F_w(x) = (3^n x + d N_w) / 2^s with N_w independent of d; inverse I_w(y) = (2^s y - d N_w)/3^n.
L^d_{n,s} f(y) = 3^n 2^{-s} sum_{w: |w|=n, sum=s, 2^s y = d N_w mod 3^n} f(I_w(y) mod q).
C7: gcd(q, d) = 1  =>  sum_y |L^d f(y)| = sum_y |L^1 f_d(y)|, f_d(r) = f(d r)  (exact, all y mod 3^n q).
C8: q = p | d  =>  sum_{s=n}^{4n} avg_y |L^d f(y)| does not decay in n (no averaging over words mod p).
"""
from __future__ import annotations

import itertools
from fractions import Fraction


def words(n: int, s: int):
    for cut in itertools.combinations(range(1, s), n - 1):
        b = (0,) + cut + (s,)
        yield tuple(b[i + 1] - b[i] for i in range(n))


def N(w: tuple[int, ...]) -> int:
    # F_w(x) = (3^n x + d N)/2^s, built step by step with x symbolic: value = (A x + d B)/2^E
    A, B, E = 1, 0, 0
    for e in w:
        A, B, E = 3 * A, 3 * B + 2**E, E + e  # (3*(Ax+dB)/2^E + d)/2^e
    return B


def L(d: int, n: int, s: int, q: int, f: list[Fraction], y: int) -> Fraction:
    tot = Fraction(0)
    for w in words(n, s):
        num = 2**s * y - d * N(w)
        if num % 3**n == 0:
            tot += f[(num // 3**n) % q]
    return Fraction(3**n, 2**s) * tot


def check_forward(d: int) -> bool:
    for w in [(1,), (2, 1), (1, 3, 2), (2, 2, 1, 1)]:
        n, s = len(w), sum(w)
        for x in range(1, 200, 2):
            y, ok = x, True
            for e in w:
                if y % 2 == 0:
                    ok = False
                    break
                y = (3 * y + d) // 2
                for _ in range(e - 1):
                    if y % 2:
                        ok = False
                        break
                    y //= 2
            if ok and 2**s * y != 3**n * x + d * N(w):
                return False
    return True


def main() -> None:
    print("forward formula F_w = (3^n x + d N_w)/2^s:", all(check_forward(d) for d in (1, 5, 29)))
    # C7
    for d, q in [(29, 5), (29, 7), (5, 7), (1091, 5), (23, 11)]:
        f = [Fraction(1) if r == 1 else Fraction(-1) if r == 2 else Fraction(0) for r in range(q)]
        fd = [f[(d * r) % q] for r in range(q)]
        ok = True
        for n in (1, 2, 3):
            for s in range(n, 4 * n + 1):
                a = sum(abs(L(d, n, s, q, f, y)) for y in range(3**n * q))
                b = sum(abs(L(1, n, s, q, fd, y)) for y in range(3**n * q))
                ok &= a == b
        print(f"C7 d={d} q={q}: sum_y|L^d f| == sum_y|L^1 f_d| for n<=3, n<=s<=4n: {ok}")
    # C8 and the coprime contrast
    for d, q in [(5, 5), (29, 29), (29, 5)]:
        f = [Fraction(0)] * q
        f[1], f[2] = Fraction(1), Fraction(-1)
        row = []
        for n in (1, 2, 3, 4, 5):
            tot = Fraction(0)
            for s in range(n, 4 * n + 1):
                tot += Fraction(sum(abs(L(d, n, s, q, f, y)) for y in range(3**n * q)), 3**n * q)
            row.append(f"{float(tot):.4f}")
        tag = "q | d" if d % q == 0 else "gcd(q,d)=1"
        print(f"C8 d={d} q={q} ({tag}): sum_s avg_y |L f| for n=1..5: {row}; avg|f| = {2 / q:.4f}")


if __name__ == "__main__":
    main()
