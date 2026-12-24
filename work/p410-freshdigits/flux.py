"""Flux check: F_k(N) = sum_{odd m <= N} (3*1_{3|m} - 1) b(m/3^k)/m should tend to (1/2) ln(4/3) D
for every k (the scalar that the gap heat flow carries from level 1 to level k)."""
import math
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
from ref import b_grid  # noqa: E402

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
toys = {"const1": (lambda y: 1.0, 1.0), "y=1mod4": (lambda y: 1.0 if y % 4 == 1 else 0.0, 0.5)}
for name, (f, D) in toys.items():
    for k in range(1, 7):
        s = 0.0
        out = []
        for m in range(1, N + 1, 2):
            v = b_grid(m, k, 3, 1, f) / m
            s += 2 * v if m % 3 == 0 else -v
            if m + 2 > N // 4 and not out:
                out.append(s)
        print(name, k, f"F(N/4)={out[0]:.6f} F(N)={s:.6f} pred={0.5*math.log(4/3)*D:.6f}")
