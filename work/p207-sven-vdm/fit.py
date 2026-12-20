"""Fit local slopes d log q / d log j from survive.py pop logs (Pandoro207)."""

from __future__ import annotations

import math
import re
import sys


def parse(path: str) -> list[tuple[str, dict[int, float]]]:
    runs: list[tuple[str, dict[int, float]]] = []
    for line in open(path):
        if line.startswith("world"):
            runs.append((line.strip(), {}))
        m = re.match(r"\s*j=\s*(\d+) log q=([-+.\d]+)", line)
        if m and runs:
            runs[-1][1][int(m.group(1))] = float(m.group(2))
    return runs


def ls(pts: dict[int, float], lo: int, hi: int) -> float:
    xs = [(math.log(j), v) for j, v in pts.items() if lo <= j <= hi]
    if len(xs) < 2:
        return float("nan")
    mx = sum(x for x, _ in xs) / len(xs)
    my = sum(y for _, y in xs) / len(xs)
    return sum((x - mx) * (y - my) for x, y in xs) / sum((x - mx) ** 2 for x, _ in xs)


if __name__ == "__main__":
  for p in sys.argv[1:]:
    for head, pts in parse(p):
        w = [(64, 512), (512, 4096), (1024, 8192), (2048, 16384), (4096, 32768)]
        print(head[:95])
        print("   slopes " + "  ".join(f"[{a},{b}]:{ls(pts, a, b):+.2f}" for a, b in w))
