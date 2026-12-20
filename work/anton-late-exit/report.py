"""Tables and fits for le.py census output.  python3 -I -B report.py census_*.jsonl"""

from __future__ import annotations

import json
import math
import sys

CAPS = ["3X", "kX", "X^1.5"]
GAMMA = 1 - (
    -(math.log(2, 3)) * math.log2(math.log(2, 3))
    - (1 - math.log(2, 3)) * math.log2(1 - math.log(2, 3))
)


def fit(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    """Least squares y = c + s x; returns slope, intercept, rms residual."""
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    s = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    c = my - s * mx
    rms = math.sqrt(sum((y - c - s * x) ** 2 for x, y in zip(xs, ys)) / n)
    return s, c, rms


def main(paths: list[str]) -> None:
    rows: dict[str, list[dict]] = {}
    for p in paths:
        for line in open(p):
            r = json.loads(line)
            rows.setdefault(r["world"], []).append(r)
    print(f"gamma = {GAMMA:.6f}")
    for world, rs in rows.items():
        rs.sort(key=lambda r: r["k"])
        print(f"\n### {world}\n")
        print(
            "| k | S(3X)/XN | E(3X)/XN | S(kX)/XN | E(kX)/XN | S(X^1.5)/XN | E(X^1.5)/XN |"
        )
        print("|---:|---:|---:|---:|---:|---:|---:|")
        for r in rs:
            cells = []
            for c in CAPS:
                cells += [f"{r[c]['S_ratio']:.5f}", f"{r[c]['E_ratio']:.5f}"]
            print(f"| {r['k']} | " + " | ".join(cells) + " |")
        for lo in (10, 14, 18):
            sel = [r for r in rs if r["k"] >= lo]
            if len(sel) < 4:
                continue
            ks = [r["k"] for r in sel]
            for c in CAPS:
                ys = [r[c]["S_ratio"] for r in sel]
                if min(ys) <= 0:
                    continue
                ly = [math.log(y) for y in ys]
                a, _, ra = fit([math.log(k) for k in ks], ly)
                b, _, rb = fit([k * math.log(2) for k in ks], ly)
                print(
                    f"fit {world} cap {c} k={ks[0]}..{ks[-1]}: "
                    f"S/XN ~ k^{a:.3f} (rms {ra:.3f}) ; ~ X^{b:.4f} (rms {rb:.3f})"
                )


if __name__ == "__main__":
    main(sys.argv[1:])
