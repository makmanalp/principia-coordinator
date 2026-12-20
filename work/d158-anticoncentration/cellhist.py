#!/usr/bin/env python3
"""Dingus158: stdlib reference. First-hit date of 1 for x = 3t+2, t in one aligned top-bit cell (3x+1).
usage: cellhist.py k cells cell  -> the dates with their shares, pooled share alongside."""
import sys
from collections import Counter
def tau(n):
    s = 0
    while n != 1:
        n = (3 * n + 1) // 2 if n & 1 else n // 2
        s += 1
    return s
k, cells, cell = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
M = 1 << k
size = M // cells
pooled = Counter(); mine = Counter()
for t in range(M, 2 * M):
    s = tau(3 * t + 2)
    pooled[s] += 1
    if (t - M) // size == cell:
        mine[s] += 1
top = max(mine.values())
print(f"k={k} cells={cells} cell={cell} rows={size} max share in cell={top/size:.4f} pooled max share={max(pooled.values())/M:.4f}")
for s in sorted(mine):
    if mine[s] >= 0.01 * size:
        print(f"  date {s}: cell share {mine[s]/size:.4f}  pooled share {pooled[s]/M:.4f}")
