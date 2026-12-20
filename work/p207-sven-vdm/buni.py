"""B-uniformity of the triple bound: q_3(n) * (1 + n/B^2)^(3/2) at n = M B^2 (Pandoro207)."""

from __future__ import annotations

import ast
import math
import sys

from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fit import parse  # noqa: E402


def interp(pts: dict[int, float], n: float) -> float:
    js = sorted(pts)
    for a, b in zip(js, js[1:]):
        if a <= n <= b:
            u = (math.log(n) - math.log(a)) / (math.log(b) - math.log(a))
            return pts[a] + u * (pts[b] - pts[a])
    return float("nan")


for head, pts in parse(sys.argv[1]):
    if "forms [(0, 0), (" not in head or "c=3" not in head or "depth" in head:
        continue
    forms = ast.literal_eval(head[head.index("forms ") + 6 : head.index(" c=")])
    ts = [t for t, _ in forms]
    B = 1 + max(ts) - min(ts) + math.log(2 + max(abs(y) for _, y in forms))
    row = []
    for M in (1, 4, 16, 64):
        lq = interp(pts, M * B * B)
        row.append(f"M={M}: q={math.exp(lq):.2e} q*(1+M)^1.5={math.exp(lq) * (1 + M) ** 1.5:.2f}")
    print(head.split(" forms")[0], forms, f"B={B:.1f}", " | ".join(row))
