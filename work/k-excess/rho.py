"""Real-shadow commutation test: rho(H(x)) vs H(rho(x)) for x in K (12/21 blocks), exact 2-adic mod 2^P.

rho(w) = -(1/3) * sum_{i>=0} e^{-phi_i(w)}, phi_i = i*log3 - (letter sum of first i letters)*log2.
A real-bounded chart tree for H forces rho(H(x)) = H(rho(x)) for every x in K (paper lemma).
Usage: python3 -I rho.py
"""

import math
import random
from fractions import Fraction


def point_mod(word: list[int], prec: int, tail: int = -7) -> int:
    m = 1 << prec
    inv3 = pow(3, -1, m)
    z = tail % m
    for e in reversed(word):
        z = ((z << e) - 1) * inv3 % m
    return z


def itinerary(y: int, prec: int, maxsum: int) -> list[int]:
    """Odd-map letters of y (known mod 2^prec) up to letter sum maxsum."""
    m = 1 << prec
    out: list[int] = []
    s = 0
    while s < maxsum:
        t = (3 * y + 1) % m
        if t == 0:
            break
        e = (t & -t).bit_length() - 1
        out.append(e)
        s += e
        y = (t >> e)
        prec -= e
        m = 1 << prec
        y %= m
    return out


def rho(letters: list[int]) -> tuple[float, float]:
    """Partial sum of rho and the final phi (convergence needs phi -> +inf)."""
    tot, phi = 0.0, 0.0
    for e in letters:
        tot += math.exp(-phi)
        phi += math.log(3) - e * math.log(2)
    return -tot / 3, phi


def main() -> None:
    random.seed(1)
    nblocks, prec = 400, 1400
    maps = [(1, 0, 1), (4, 1, 3), (4, -1, 3), (8, -5, 9), (5, 14, 3), (10, 25, 9), (2, 9, 1), (7, 3, 1)]
    for N, k, d in maps:
        worst, fell = 0.0, 0
        for _ in range(6):
            blocks = [random.choice([(1, 2), (2, 1)]) for _ in range(nblocks)]
            word = [e for b in blocks for e in b]
            x = point_mod(word, prec)
            rx, _ = rho(word)
            y = (N * x + k) * pow(d, -1, 1 << prec) % (1 << prec)
            ly = itinerary(y, prec, 3 * nblocks - 40)
            ry, phiy = rho(ly)
            if phiy < 5:
                fell += 1
                continue
            worst = max(worst, abs(ry - (N * rx + k) / d))
        print(f"H=({N}x{k:+d})/{d}: samples falling behind {fell}/6, max |rho(Hx)-H(rho x)| = {worst:.2e}")
    # exact rational check at x=-5 for 2x+9 (rho(-1) = -1)
    print("2x+9 at -5:", 2 * Fraction(-5) + 9)


if __name__ == "__main__":
    main()
