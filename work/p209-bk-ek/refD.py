"""Stdlib check of the lag-window misses D_{0}(J), D_{0,1}(J) of n-a41988e335 on strict rows."""
import sys
from ref import step, deadline
def run(k: int, b: int, J: int) -> tuple[int, int]:
    c = 2 if b == 1 else 1
    d0 = d01 = 0
    for t in range(2**k, 2 ** (k + 1)):
        x = 3 * t + c; y = 3 * x + 2 * b; gap = 1; ok = True
        xs, ys = x, y
        for _ in range(k):
            gap += (ys & 1) - (xs & 1)
            if gap <= 0: ok = False; break
            xs, ys = step(xs, b), step(ys, b)
        if not ok: continue
        for _ in range(J): x, y = step(x, b), step(y, b)
        if x != y:
            d0 += 1
            if x != step(y, b): d01 += 1
    return d0, d01
k, b = int(sys.argv[1]), int(sys.argv[2])
J = int(sys.argv[3]) if len(sys.argv) > 3 else deadline(k, 0.0)
print(*run(k, b, J))
