"""Markdown tables from fc.py output.  Usage: python3 -I -B report.py census.jsonl clock.jsonl"""

from __future__ import annotations

import json
import math
import sys


def load(path: str) -> list[dict]:
    with open(path) as fh:
        return [json.loads(line) for line in fh if line.strip()]


def p_L(X: int, N: int, k: int, cap: float | None) -> float:
    if cap is None:
        return 0.0
    return min(1.0, (2 * X + N) / (cap - 1.5**k))


def cap_of(r: dict) -> float | None:
    lab, X, k = r["label"], r["X"], r["k"]
    if lab.endswith("@3X"):
        return 3.0 * X
    if lab.endswith("@kX"):
        return float(k * X)
    return None


def t_errors(rows: list[dict], ks: list[int]) -> None:
    print(
        "| world | label | k | N | B_k | e_Z | bound (2) | e_J | ‖E_Z‖_F | log_N ‖E_Z‖_F | ‖E_Z‖/N | ‖E_J‖/N |"
    )
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in rows:
        if r["k"] not in ks:
            continue
        X, N, k = r["X"], r["N"], r["k"]
        avgF = sum(r["Fk"][1:]) / 16
        bound = avgF + 2 * p_L(X, N, k, cap_of(r)) * 15 / 16
        ez = math.sqrt(r["EZ_sq"])
        ej = math.sqrt(r["EJ_sq"])
        ln = math.log(ez) / math.log(N) if ez > 0 else float("nan")
        print(
            f"| {r['world']} | {r['label']} | {k} | {N} | {r['B']:.4f} | {r['eZ']:.4f} | {min(bound, 9.99):.3f} | "
            f"{r['eJ']:.4f} | {ez:.0f} | {ln:.3f} | {ez / N:.3f} | {ej / N:.3f} |"
        )


def t_comp(rows: list[dict], hs: list[str]) -> None:
    seen = set()
    print(
        "| world | k | h | late (exact) | failed comparisons | ε = late + failed | sqrt((h+1)/k) | sample |"
    )
    print("|---|--:|--:|--:|--:|--:|--:|---|")
    for r in rows:
        key = (r["world"], r["k"])
        if key in seen:
            continue
        seen.add(key)
        for h in hs:
            c = r["comp"].get(h)
            if c is None:
                continue
            smp = "full" if r["comp_full"] else str(r["comp_sample"])
            print(
                f"| {r['world']} | {r['k']} | {h} | {c['late_exact']:.4f} | {c['fail']:.4f} | {c['eps']:.4f} | "
                f"{math.sqrt((int(h) + 1) / r['k']):.3f} | {smp} |"
            )


def t_anchor(rows: list[dict], hs: list[str], ks: list[int], labels: set[str]) -> None:
    print(
        "| world | label | k | h | B_k | A_k(h,⌊k/2⌋) | C (central) | \\|B−A\\| | \\|B−C\\| | (h/k)^(1/4) | (h/k)^(1/3) | "
        "actual disagree, merged | actual disagree, failed | zeros in late cells |"
    )
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in rows:
        if r["k"] not in ks or r["label"] not in labels:
            continue
        for h in hs:
            if h not in r["A"]:
                continue
            A, C, B, k = r["A"][h], r["C"][h], r["B"], r["k"]
            c = r["comp"][h]
            cs = "–" if C is None else f"{C:.4f}"
            dc = "–" if C is None else f"{abs(B - C):.4f}"
            print(
                f"| {r['world']} | {r['label']} | {k} | {h} | {B:.4f} | {A:.4f} | {cs} | {abs(B - A):.4f} | {dc} | "
                f"{(int(h) / k) ** 0.25:.3f} | {(int(h) / k) ** (1 / 3):.3f} | {c['dis_merged']:.4f} | "
                f"{c['dis_failed']:.4f} | {c['zero_in_late']:.4f} |"
            )


def t_cells(rows: list[dict], world: str, k: int, h: str) -> None:
    for r in rows:
        if r["world"] == world and r["k"] == k:
            c = r["comp"][h]
            print(f"world {world}, k={k}, h={h} (fractions of the octave)\n")
            print(
                "| t | π_ht (exact) | cell share | failed share | failure rate in cell |"
            )
            print("|--:|--:|--:|--:|--:|")
            for t, (share, fail) in c["per_t"].items():
                pi = math.comb(int(t) - 1, int(h) - 1) / 2 ** int(t)
                rate = fail / share if share else 0.0
                print(f"| {t} | {pi:.4f} | {share:.4f} | {fail:.4f} | {rate:.3f} |")
            return


def t_offsets(rows: list[dict], world: str, label: str, k: int) -> None:
    for r in rows:
        if r["world"] == world and r["label"] == label and r["k"] == k:
            print(f"world {world}, label {label}, k={k}\n")
            print("| c | error rate per column (offset c) | F_k(c) |")
            print("|--:|--:|--:|")
            for c in range(1, 16):
                print(f"| {c} | {r['eZ_per_c'][c]:.4f} | {r['Fk'][c]:.4f} |")
            return


def t_clock(path: str) -> None:
    print(
        "| h | l | TV(D_(h+l), 2h+D_l) (exact, enclosure) | erichou bound 2h·max p_a·max p_b | h/l | sqrt(h/l) |"
    )
    print("|--:|--:|--:|--:|--:|--:|")
    for r in load(path):
        print(
            f"| {r['h']} | {r['l']} | {r['tv_lo']:.6f} (+{r['tv_hi'] - r['tv_lo']:.0e}) | {r['eric_bound']:.6f} | "
            f"{r['h_over_l']:.4f} | {r['sqrt_h_over_l']:.4f} |"
        )


def main() -> None:
    rows = load(sys.argv[1])
    rows.sort(key=lambda r: (r["world"], r["label"], r["k"]))
    which = sys.argv[3] if len(sys.argv) > 3 else "all"
    if which in ("all", "errors"):
        t_errors(rows, [12, 14, 16, 18, 20, 22, 24, 26])
    if which in ("all", "comp"):
        t_comp(sorted(rows, key=lambda r: (r["world"], r["k"])), ["1", "2", "4", "8"])
    if which in ("all", "anchor"):
        t_anchor(
            rows,
            ["1", "2", "4", "8"],
            [14, 18, 22, 26],
            {"cyc", "stay@3X", "stay@kX", "reach1", "cyc@3X"},
        )
    if which in ("all", "cells"):
        t_cells(rows, "3x+1", 20, "4")
        t_cells(rows, "3x-1", 20, "4")
        t_cells(rows, "3x+5", 20, "4")
    if which in ("all", "offsets"):
        t_offsets(rows, "3x-1", "cyc", 20)
        t_offsets(rows, "3x+1", "stay@kX", 20)
    if which in ("all", "clock"):
        t_clock(sys.argv[2])


if __name__ == "__main__":
    main()
