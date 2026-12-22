"""Residue sieve mod 2^k for T(n) = n/2 or (3n+1)/2 (and 3x+d worlds).

A residue r mod 2^k is *decided* if the first j <= k forced steps give a
coefficient 3^q / 2^j < 1 (then every n = r mod 2^k, n large, drops below n:
the Terras/Everett stopping-time sieve). Counts survivors for k <= KMAX and
checks that r = 2^k - 1 (the 2-adic fixed point -1) always survives.
Bounds fixed in advance: KMAX = 24, worlds d = 1, -1, 5.
"""

import sys

KMAX = 24


def survivors(k: int) -> tuple[int, bool]:
    """Return (#undecided residues mod 2^k, whether 2^k-1 is undecided)."""
    # The forced parity word of r mod 2^k depends only on r (Terras), and
    # 'decided' depends only on the counts (q, j), so d does not matter.
    count = 0
    minus_one_survives = False
    for r in range(2**k):
        x, q, alive = r, 0, True
        for j in range(1, k + 1):
            if x % 2:
                q += 1
                x = (3 * x + 1) // 2
            else:
                x //= 2
            if 3**q < 2**j:
                alive = False
                break
        if alive:
            count += 1
            if r == 2**k - 1:
                minus_one_survives = True
    return count, minus_one_survives


def mountain(k: int, m: int) -> bool:
    """Check T^j(2^k m - 1) = 3^j 2^(k-j) m - 1 for j <= k (Conway's mountain)."""
    x = 2**k * m - 1
    for j in range(1, k + 1):
        x = (3 * x + 1) // 2 if x % 2 else x // 2
        if x != 3**j * 2 ** (k - j) * m - 1:
            return False
    return True


def main() -> None:
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else KMAX
    for k in range(1, kmax + 1):
        c, s = survivors(k)
        print(f"k={k:2d} survivors={c:8d} share={c / 2**k:.5f} minus_one_survives={s}")
    ok = all(mountain(k, m) for k in range(1, 40) for m in range(1, 50))
    print("mountain identity k<40, m<50:", ok)
    # Broken input: drop the +1 (map 3n/2 on odds); the identity must fail.
    x = 2**5 * 3 - 1
    y = (3 * x) // 2
    print("broken map (3x)/2 gives", y, "expected", 3 * 2**4 * 3 - 1, "->", y == 3 * 2**4 * 3 - 1)


if __name__ == "__main__":
    main()
