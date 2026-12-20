"""Fit the exact nonfusion mass m_k = sqrt(k)*surv(k-3)(1,2) (from surv_t0_33.txt)."""

import math
import sys


def lsq(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    a = my - b * mx
    res = max(abs(a + b * x - y) for x, y in zip(xs, ys))
    return a, b, res


rows = [tuple(map(int, ln.split())) for ln in open(sys.argv[1]) if ln.strip()]
m = {t + 3: math.sqrt(t + 3) * live / 2**t for t, live, _ in rows}
for k in range(12, 37):
    print(k, 8 * rows[k - 3][1], f"{m[k]:.4f}", f"{m[k] - m[k - 1]:+.4f}")
for lo, hi in ((12, 28), (12, 36), (20, 36)):
    ks = list(range(lo, hi + 1))
    ys = [m[k] for k in ks]
    for name, f in (
        ("c - a/sqrt k", lambda k: 1 / math.sqrt(k)),
        ("c - a log k/sqrt k", lambda k: math.log(k) / math.sqrt(k)),
        ("c - a/k", lambda k: 1 / k),
    ):
        c, b, res = lsq([f(k) for k in ks], ys)
        print(f"k={lo}..{hi} {name:20s} c={c:.3f} a={-b:.3f} maxres={res:.4f}")
