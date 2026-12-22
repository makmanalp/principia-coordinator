"""Paper 09 stopped inverse process: exact path counts N[n][j] and Z_j(p,s).

Backward process in shifted v (world 3x+d, v = x + d): v -> 2v - d (weight 1-p, always),
v -> 2v/3 (weight p, if 3 | v). Z_j(p,s) = sum over paths ending at their j-th division,
of depth n <= NMAX, of (3p)^j (1-p)^(n-j). Truncation at depth NMAX is the only approximation.
Usage: python3 -I zj.py d s NMAX
"""
import math
import sys


def counts(d: int, s: int, nmax: int) -> list[list[int]]:
    """N[n][j]: number of backward paths of depth n whose last step is the j-th division."""
    N = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    level = [(s, 0)]
    for n in range(1, nmax + 1):
        nxt = []
        for v, j in level:
            nxt.append((2 * v - d, j))
            if v % 3 == 0:
                nxt.append((2 * v // 3, j + 1))
                N[n][j + 1] += 1
        level = nxt
    return N


def zj(N: list[list[int]], p: float, j: int) -> float:
    return sum(N[n][j] * (3 * p) ** j * (1 - p) ** (n - j) for n in range(len(N)))


if __name__ == "__main__":
    d, s, nmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    N = counts(d, s, nmax)
    gam = math.log2(3)
    print(f"world 3x{d:+d}  s={s}  NMAX={nmax}")
    print(" j   Z_j(5/7)   Z_j(3/4)   nmin/j")
    for j in range(1, int(nmax / 1.85) + 1):
        nmin = next((n for n in range(nmax + 1) if N[n][j]), None)
        print(f"{j:2d} {zj(N, 5/7, j):10.4g} {zj(N, 3/4, j):10.4g}   {nmin / j if nmin else float('nan'):.3f}")
