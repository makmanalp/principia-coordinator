"""Tables from rm.py output: remaining mass by cutoff, k-trend, top least-member pairs.

Run: python3 report.py data/rm_*.jsonl.gz > tables.md
"""

from __future__ import annotations

import gzip
import json
import math
import sys


def cut(pairs: list[list[int]], b: int) -> int:
    return sum(v for lo, hi, v in pairs if hi <= b)


def main() -> None:
    rows: list[dict] = []
    for path in sys.argv[1:]:
        opener = gzip.open if path.endswith(".gz") else open
        with opener(path, "rt") as fh:
            rows += [json.loads(line) for line in fh if line.strip()]
    groups: dict[tuple[str, str, str], list[dict]] = {}
    for r in rows:
        groups.setdefault((r["world"], r["cap"], r["bit"]), []).append(r)
    print("# Remaining delayed-label mass by least members (rm.py)\n")
    print(
        "Per XN, summed over depths. R(B) = disagreements with both least members <= B."
    )
    print("sqrt(k)·R(k^3) is the k^(-1/2) comparison. Top pairs at B = k^3, share of")
    print("R(k^3). #C = components of [1, L] with least member <= k^3.\n")
    for (world, cap, bit), rs in sorted(groups.items()):
        rs.sort(key=lambda r: r["k"])
        print(f"## {world}, cap {cap}, bit {bit}\n")
        print(
            "| k | D_all | R(16) | R(256) | R(k^2) | R(k^3) | sqrt(k)R(k^3) | #C | top pairs (a,b):share |"
        )
        print("|---:|---:|---:|---:|---:|---:|---:|---:|---|")
        for r in rs:
            k, xn, p = r["k"], r["XN"], r["pairs"]
            rk3 = cut(p, k**3)
            vals = [cut(p, 16), cut(p, 256), cut(p, k * k), rk3]
            tops = ", ".join(f"({lo},{hi}):{v / rk3:.2f}" for lo, hi, v in p[:3] if rk3)
            print(
                f"| {k} | {r['D_all'] / xn:.4f} | "
                + " | ".join(f"{v / xn:.4f}" for v in vals)
                + f" | {math.sqrt(k) * rk3 / xn:.4f} | {r['ncomps']} | {tops} |"
            )
        print()


if __name__ == "__main__":
    main()
