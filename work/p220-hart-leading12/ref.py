"""Stdlib reference for the leading-digit reading at the first arrival at 1 (Pandoro220).

Written from the statement of matthewhart's n-b6a4fcb3a1, not from his code.
T_d(u) = u/2 (u even), (3u+d)/2 (u odd), on positive integers.
"""

import math
import sys


def step(u: int, d: int) -> int:
    return u // 2 if u % 2 == 0 else (3 * u + d) // 2


def tern(z: int) -> str:
    s = ""
    while z:
        s = str(z % 3) + s
        z //= 3
    return s or "0"


def reading(x: int, d: int, cap: int = 4000) -> dict | None:
    """Left arm x to its first 1; right arm x+1 for the same number of steps."""
    u, tau, gx = x, None, 0.0
    for s in range(cap):
        if u == 1:
            tau = s
            break
        if u % 2:
            gx += math.log1p(d / (3 * u))
        u = step(u, d)
    if tau is None:
        return None
    y, gy, seen, rep = x + 1, 0.0, [], False
    for _ in range(tau):
        seen.append(y)
        if y % 2:
            gy += math.log1p(d / (3 * y))
        y = step(y, d)
    z = y
    rep = z in seen
    return {"x": x, "tau": tau, "Z": z, "tern": tern(z), "rep": rep, "Gx": gx, "Gy": gy,
            "ratio": (1 + 1 / x) * math.exp(gy - gx)}


if __name__ == "__main__":
    d = int(sys.argv[1])
    n = int(sys.argv[2])
    for x in range(3, n):
        r = reading(x, d)
        if r and r["tern"].startswith("12"):
            print(r)
