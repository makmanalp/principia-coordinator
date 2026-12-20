"""Small exact checks for n-b6a4fcb3a1 (Pandoro220): identity (8), small readings, rotation constants."""

import math
import random
from fractions import Fraction

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ref import reading, step, tern  # noqa: E402


def pref(z: int, p: str) -> bool:
    return tern(z).startswith(p)


def K(z: int) -> bool:
    return pref(z, "10")


def J(z: int) -> bool:
    t = tern(z)
    return t[:3] in ("110", "111", "112", "120")


def main() -> None:
    # (8) J(z) = K(T^2 z), d = 1
    bad = [z for z in range(1, 2_000_000) if J(z) != K(step(step(z, 1), 1))]
    print("identity (8) violations z<2e6:", len(bad), bad[:5])
    rng = random.Random(220)
    bad2 = 0
    for _ in range(200_000):
        z = rng.randrange(1, 3 ** rng.randrange(5, 300))
        bad2 += J(z) != K(step(step(z, 1), 1))
    print("identity (8) violations, 2e5 random z < 3^300:", bad2)
    # mutant of (8): K(T z) instead of K(T^2 z)
    badm = sum(J(z) != K(step(z, 1)) for z in range(1, 10_000))
    print("mutant J(z)=K(Tz) violations z<1e4:", badm)
    # (8) in 3x-1 and 3x+5 (the identity is about leading digits, should be world-free for large z?)
    for d in (-1, 5):
        b = [z for z in range(1, 200_000) if J(z) != K(step(step(z, d), d))]
        print(f"identity (8) in 3x{d:+d}: violations z<2e5:", len(b), b[:8])
    # small readings x = 2..9 in 3x+1
    print("readings x=2..9:", [reading(x, 1)["Z"] for x in range(2, 10)])
    # rotation: 8 points j*log3(3/2) mod 1, max circular gap, multiplicative
    def maxgap(n: int) -> float:
        pts = sorted((j * math.log(1.5) / math.log(3)) % 1 for j in range(n))
        gaps = [b - a for a, b in zip(pts, pts[1:])] + [1 - pts[-1] + pts[0]]
        return 3 ** max(gaps)
    g8 = maxgap(8)
    print("8 points: max gap (mult.)", g8, "32/27 =", 32 / 27, "perturbed", g8 * (1 + 1 / 3072) ** 7, "< 6/5:",
          g8 * (1 + 1 / 3072) ** 7 < 1.2)
    g65 = maxgap(65)
    print("65 points: max gap", g65, "2^46/3^29 =", 2**46 / 3**29, "perturbed",
          g65 * (1 + 1 / 6144) ** 64, "< 27/26 =", 27 / 26)
    print("exact: (2^46/3^29)*(1+1/6144)^64 < 27/26:",
          Fraction(2**46, 3**29) * Fraction(6145, 6144) ** 64 < Fraction(27, 26))
    # margins of (5)
    print("exp(-0.404) =", math.exp(-0.404), "> 2/3;  (1+1/9)*exp(.404) =", (10 / 9) * math.exp(0.404), "< 5/3 ?")
    print("(1+1/10)*1.5 =", 1.65, "  stronger: 0.404+1/1024 =", 0.404 + 1 / 1024, "< ln1.5 =", math.log(1.5))


if __name__ == "__main__":
    main()
