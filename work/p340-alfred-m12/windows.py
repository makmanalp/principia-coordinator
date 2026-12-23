"""Pandoro340: carry-free and common-clock checks on J' = [-244, 16] for n-efa965fbf2, ranks r < R, m <= 12."""

from __future__ import annotations

import random

S, K, R = 114208327604, 72057431991, 217075768
q = pow(S, -1, K)
LP, LF = 244, 16


def a(j: int) -> int:
    return (j * S) // K


def main() -> None:
    res = {j: j * S % K for j in range(-LP, LF + 1)}
    mx = max(res.values())
    print(f"max_(j in J') (jS mod K) = {mx}; equals K-R: {mx == K - R}; argmax: {[j for j, v in res.items() if v == mx]}")
    # carry-free for rank r: r + (jS mod K) < K for all j in J'  <=>  r <= R-1; with partner m: r+m <= R-1
    rng = random.Random(340)
    ranks = [0, 1, R - 13, R - 2, R - 1] + [rng.randrange(R) for _ in range(300)]
    bad = 0
    for r in ranks:
        i = r * q % K
        assert i * S % K == r
        bad += any(a(i + j) - a(i) != a(j) for j in range(-LP, LF + 1))
        for m in range(1, 13):
            if r + m < R:
                n = m * q % K
                P = (n * S - m) // K
                bad += any(a(i + n + j) - a(i + j) != P for j in range(-LP, LF + 1))
    print(f"spot ranks {len(ranks)} x (window shape + partners m<=12): failures {bad}")
    # negative control: rank R (not allowed) must break the shape somewhere on J'
    i = R * q % K
    print("rank R breaks the shape (expected True):", any(a(i + j) - a(i) != a(j) for j in range(-LP, LF + 1)))
    i = (R - 12) * q % K
    n = 12 * q % K
    P = (n * S - 12) // K
    print("pair (R-12, R) breaks the common clock (expected True):",
          any(a(i + n + j) - a(i + j) != P for j in range(-LP, LF + 1)))


if __name__ == "__main__":
    main()
