"""Tables and fits for l6.py output.  python3 -I -B report.py data/l6_*.jsonl"""

from __future__ import annotations

import json
import math
import sys

CAPS = ["3X", "kX", "X^1.5", "64X"]


def fit(xs: list[float], ys: list[float]) -> tuple[float, float]:
    """Least squares y = c + s x; returns slope and rms residual."""
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    s = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    c = my - s * mx
    return s, math.sqrt(sum((y - c - s * x) ** 2 for x, y in zip(xs, ys)) / n)


def main(paths: list[str]) -> None:
    for p in paths:
        rows = [json.loads(line) for line in open(p)]
        world = rows[0]["world"]
        for c in CAPS:
            print(f"\n#### {world}, cap {c}\n")
            print(
                "| k | late/XN | (k,6k]/XN | >6k/XN | (6k,6.53k]/XN | >6k / late "
                "| tau max | #mins | top mins (share of >6k) | min<X^1/2 | min<X^1/4 |"
            )
            print("|" + "---:|" * 11)
            ks: list[float] = []
            ys: list[float] = []
            for r in rows:
                d = r[c]
                XN, k, late, aft = r["XN"], r["k"], d["late"], d["after6k"]
                if aft:
                    ks.append(k)
                    ys.append(math.log(aft / XN))
                tops = ", ".join(f"{v} ({w / aft:.0%})" for v, w in d["top_min"][:4])
                b = d["below"]
                print(
                    f"| {k} | {late / XN:.5f} | {(late - aft) / XN:.5f} | {aft / XN:.2e} "
                    f"| {d['6k_c'] / XN:.2e} | {aft / late if late else 0:.2e} "
                    f"| {d['taumax']} | {d['n_min']} | {tops} "
                    f"| {b['<X^1/2'] / aft if aft else 0:.2f} "
                    f"| {b['<X^1/4'] / aft if aft else 0:.2f} |"
                )
            if len(ks) >= 4:
                sx, rx = fit([k * math.log(2) for k in ks], ys)
                sk, rk = fit([math.log(k) for k in ks], ys)
                print(
                    f"\nfit >6k/XN over the {len(ks)} nonzero k in {int(min(ks))}..{int(max(ks))}: "
                    f"X^{sx:.3f} (rms {rx:.2f}); k^{sk:.2f} (rms {rk:.2f})"
                )
            else:
                print(f"\n>6k mass nonzero at only {len(ks)} k: no fit")


if __name__ == "__main__":
    main(sys.argv[1:])
