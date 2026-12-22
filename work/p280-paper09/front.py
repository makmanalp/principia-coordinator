"""Front speed: alpha* solving alpha*H(1/alpha) = ln 3, and finite n_min(j)/j census over admissible s.

Admissible (Paper 09 filters / anton 22 Dec): m = s-1 > 32, m = 3 mod 4, 3 does not divide m.
Usage: python3 -I front.py MMAX NMAX JLO JHI
"""
import math
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
from zj import counts  # noqa: E402


def entropy_rate(a: float) -> float:
    q = 1 / a
    return a * (-q * math.log(q) - (1 - q) * math.log(1 - q))


def alpha_star() -> float:
    lo, hi = math.log2(3), 3.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if entropy_rate(mid) < math.log(3):
            lo = mid
        else:
            hi = mid
    return lo


if __name__ == "__main__":
    mmax, nmax, jlo, jhi = (int(a) for a in sys.argv[1:5])
    print(f"alpha* = {alpha_star():.6f}  (8/5 = 1.6, log2 3 = {math.log2(3):.6f})")
    tot = allfast = 0
    worst = []
    for m in range(33, mmax + 1):
        if m % 4 != 3 or m % 3 == 0:
            continue
        N = counts(1, m + 1, nmax)
        r = []
        for j in range(jlo, jhi + 1):
            nm = next((n for n in range(nmax + 1) if N[n][j]), nmax + 1)
            r.append(nm / j)
        tot += 1
        if max(r) < 1.6:
            allfast += 1
        worst.append((max(r), m))
    worst.sort()
    print(f"admissible m in [33,{mmax}]: {tot}; with n_min(j)/j < 8/5 for every j in [{jlo},{jhi}]: {allfast}")
    print("smallest max_j n_min(j)/j:", [(round(a, 3), m) for a, m in worst[:6]])
