"""Tables and fits from svd_floor.py JSON lines (Pandoro251, 20 Dec 2026).

Usage: report.py FILE.jsonl [...]  -> markdown to stdout.
"""

from __future__ import annotations

import json
import math
import sys


def fit(ks: list[int], ys: list[float]) -> tuple[float, float]:
    """Least squares log y = c - a log k; returns (a, rms of residuals)."""
    xs = [math.log(k) for k in ks]
    ls = [math.log(y) for y in ys]
    n = len(xs)
    mx, my = sum(xs) / n, sum(ls) / n
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ls)) / sum(
        (x - mx) ** 2 for x in xs
    )
    c = my - b * mx
    rms = math.sqrt(sum((y - c - b * x) ** 2 for x, y in zip(xs, ls)) / n)
    return -b, rms


def main(paths: list[str]) -> None:
    rows = [json.loads(line) for p in paths for line in open(p)]
    rnd = {(r["k"], r["cap"]): r["T[N/16]"] for r in rows if r["label"] == "random"}
    labels = ["3x+1", "3x-1", "3x+5", "5x+1", "random", "shuffled"]
    for cap in ("3X", "kX", "X^1.5"):
        print(f"\n### cap L = {cap}\n")
        print(
            "| label | k | N | density | ‖H‖_F² | σ1, σ2, σ3 | eff99 | T(N/32)/N | T(N/16)/N"
            " | T(N/8)/N | T(N/16)/N·k^¼ | T/T_random | width-16 err/N |"
        )
        print("|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|")
        for lab in labels:
            sel = sorted(
                (r for r in rows if r["label"] == lab and r["cap"] == cap),
                key=lambda r: r["k"],
            )
            for r in sel:
                N, k = r["N"], r["k"]
                t16 = r["T[N/16]"] / N
                rr = r["T[N/16]"] / rnd[(k, cap)] if (k, cap) in rnd else float("nan")
                top = ", ".join(f"{v:.0f}" for v in r["top"][:3])
                print(
                    f"| {lab} | {k} | {N} | {r['density']:.3f} | {r['fro2']:,} | {top} | {r['eff99']}"
                    f" | {r['T[N/32]'] / N:.3f} | {t16:.3f} | {r['T[N/8]'] / N:.3f}"
                    f" | {t16 * k**0.25:.3f} | {rr:.3f} | {math.sqrt(r['w16_err2']) / N:.3f} |"
                )
        print()
        for lab in labels:
            sel = sorted(
                (r for r in rows if r["label"] == lab and r["cap"] == cap),
                key=lambda r: r["k"],
            )
            for lo in (11, 13):
                s = [r for r in sel if r["k"] >= lo]
                if len(s) < 3:
                    continue
                a, rms = fit([r["k"] for r in s], [r["T[N/16]"] / r["N"] for r in s])
                ks = [r["k"] for r in s]
                ys = [r["T[N/16]"] / r["N"] for r in s]
                b, _ = fit([1 << k for k in ks], ys)
                msg = (
                    f"- fit {lab} cap {cap}, k={ks[0]}..{ks[-1]}: T(N/16)/N ~ k^-{a:.3f}"
                    f" (log rms {rms:.3f}), ~ X^-{b:.4f}"
                )
                if lab not in ("random", "shuffled") and all(
                    (k, cap) in rnd for k in ks
                ):
                    c, rms2 = fit(ks, [r["T[N/16]"] / rnd[(r["k"], cap)] for r in s])
                    msg += f"; T/T_random ~ k^-{c:.3f} (log rms {rms2:.3f})"
                print(msg)


if __name__ == "__main__":
    main(sys.argv[1:])
