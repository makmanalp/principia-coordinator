#!/usr/bin/env python3
"""Markdown rows from tables.py output (uses analyze.summarize)."""

from __future__ import annotations

import json
import sys

from analyze import summarize


KEEP = {20, 22, 24, 28, 32, 36, 38, 40, 42, 44}  # rows shown in the note; the full set is in out/


def main() -> None:
    print("| map | k | rows | mode | \\|C_k\\| in sample | \\|C_k\\|·√k/rows | u=v among landed | ν (uncond.) | share on C_k ± SE | ratio | per-label ratio | TV(joint, product) | disagree on C_k / product |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    seen = set()
    recs = []
    for path in sys.argv[1:]:
        for line in open(path):
            d = json.loads(line)
            recs.append((d["c"], d["k"], d))
    for c, k, d in sorted(recs, key=lambda t: ({-1: 0, 5: 1, 1: 2}[t[0]], t[1])):
        if (c, k, d["mode"]) in seen or d["C"] == 0 or (KEEP and k not in KEEP):
            continue
        seen.add((c, k, d["mode"]))
        s = summarize(d)
        name = {-1: "3x−1", 5: "3x+5", 1: "3x+1 (slow, M=29)"}[c]
        mode = "full" if d["mode"] == "full" else "sample"
        plr = ", ".join(f"{b}:{r:.3f}" for b, r in s["per_label_ratio"].items() if r is not None)
        print(f"| {name} | {k} | {s['rows']} | {mode} | {s['C']} | {s['kappa']:.3f} | {s['u_eq_v_landed']:.3f} | "
              f"{s['nu']:.4f} | {s['pC']:.4f} ± {s['se']:.4f} | {s['ratio']:.3f} | {plr} | {s['tv']:.4f} | "
              f"{s['dis_C']:.3f} / {s['dis_prod']:.3f} |")


if __name__ == "__main__":
    main()
