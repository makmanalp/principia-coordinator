"""Partial sums S_beta(K) = sum_{4<=k<=K} d_k k^-beta from a sqrt_control.py table (Pandoro302).

Exact rows are used as is; between Monte Carlo octaves d_k is interpolated linearly in (log k, log d_k).
Also prints the local decay exponent alpha = -dlog d_k / dlog k between consecutive sampled octaves.
Usage: python3 -I partial_sums.py <table> <column index of d_k (0-based)>
"""

from __future__ import annotations

import math
import sys


def main() -> None:
    path, col = sys.argv[1], int(sys.argv[2])
    pts: list[tuple[int, float]] = []
    for line in open(path):
        if line.startswith(("#", "k\t")) or "\t" not in line:
            continue
        f = line.rstrip("\n").split("\t")
        pts.append((int(f[0]), float(f[col])))
    pts.sort()
    dk: dict[int, float] = {}
    for (k1, v1), (k2, v2) in zip(pts, pts[1:]):
        for k in range(k1, k2 + 1):
            if v1 <= 0 or v2 <= 0:
                dk[k] = v1 if k == k1 else (v2 if k == k2 else 0.0)
                continue
            w = (math.log(k) - math.log(k1)) / (math.log(k2) - math.log(k1))
            dk[k] = math.exp((1 - w) * math.log(v1) + w * math.log(v2))
    print("local exponent alpha between sampled octaves (d_k ~ k^-alpha):")
    for (k1, v1), (k2, v2) in zip(pts, pts[1:]):
        if k2 >= 16 and v1 > 0 and v2 > 0:
            a = -(math.log(v2) - math.log(v1)) / (math.log(k2) - math.log(k1))
            print(f"  {k1}->{k2}: {a:.3f}")
    betas = [0.49, 0.5, 0.51, 0.75, 1.0]
    print("K\t" + "\t".join(f"S_{b}" for b in betas))
    for K in [16, 32, 64, 128, 256, 512]:
        if K not in dk:
            continue
        row = [sum(dk[k] * k ** (-b) for k in range(4, K + 1)) for b in betas]
        print(f"{K}\t" + "\t".join(f"{v:.4f}" for v in row))


if __name__ == "__main__":
    main()
