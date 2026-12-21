"""Tables from ld.py rows (stdlib). Usage: python3 report.py data/*.jsonl > tables.md"""

from __future__ import annotations

import json
import math
import sys
from collections import defaultdict

Row = dict[str, int]


def load(paths: list[str]) -> dict[tuple[str, str, int], list[Row]]:
    out: dict[tuple[str, str, int], list[Row]] = defaultdict(list)
    for p in paths:
        with open(p) as fh:
            for line in fh:
                r = json.loads(line)
                out[(r["world"], r["cap"], r["k"])].append(r)
    return out


def merge(rows: list[Row]) -> Row:
    tot: Row = defaultdict(int)
    for r in rows:
        for key, val in r.items():
            if isinstance(val, int) and key not in ("k", "t", "w", "XN"):
                tot[key] += val
    tot["XN"] = rows[0]["XN"]
    return tot


def stats(r: Row, bit: str) -> tuple[float, float, float, float, float]:
    """fail mass / XN, bit mass among the pairs, D = dis / XN, rho = dis / fail, kappa."""
    fail, dis = r["fail"], r[f"{bit}_dis"]
    f1, f2 = r[f"{bit}_f1"], r[f"{bit}_f2"]
    base = (f1 * (fail - f2) + f2 * (fail - f1)) / fail if fail else 0.0
    return (
        fail / r["XN"],
        r[f"{bit}_all1"] / r["pairs"] if r["pairs"] else 0.0,
        dis / r["XN"],
        dis / fail if fail else 0.0,
        dis / base if base else float("nan"),
    )


def fit(ks: list[int], ys: list[float]) -> str:
    pts = [(math.log(k), math.log(y)) for k, y in zip(ks, ys) if y > 0]
    if len(pts) < 3:
        return "n/a"
    n = len(pts)
    mx, my = sum(p[0] for p in pts) / n, sum(p[1] for p in pts) / n
    slope = sum((p[0] - mx) * (p[1] - my) for p in pts) / sum(
        (p[0] - mx) ** 2 for p in pts
    )
    lin = [(k * math.log(2), math.log(y)) for k, y in zip(ks, ys) if y > 0]
    lx = sum(p[0] for p in lin) / n
    s2 = sum((p[0] - lx) * (p[1] - my) for p in lin) / sum(
        (p[0] - lx) ** 2 for p in lin
    )
    return f"k^{slope:.2f} or X^{s2:.3f}"


def main() -> None:
    data = load(sys.argv[1:])
    worlds = sorted({w for w, _, _ in data})
    caps = sorted({c for _, c, _ in data})
    for bit, title in (
        ("stay", "stay label (bad = delayed walk exits)"),
        ("cyc", "cycle label (live = ends off 1)"),
    ):
        for world in worlds:
            for cap in caps:
                ks = sorted(k for w, c, k in data if w == world and c == cap)
                if not ks:
                    continue
                if bit == "cyc" and all(
                    merge(data[(world, cap, k)])["cyc_all1"] == 0 for k in ks
                ):
                    print(
                        f"\n### {world}, cap {cap}, {title}: the bit is identically 0 on every window, no disagreement\n"
                    )
                    continue
                print(f"\n### {world}, cap {cap}, {title}\n")
                print(
                    "| k | F_0 | q_0 | D_0 | rho_0 | kappa_0 | mass t>=1 | F_{>=1} | D_{>=1} | rho_{>=1} | kappa_{>=1} |"
                    + (" share A | B | C | D |" if bit == "stay" else "")
                )
                print("|---:" * (11 + (4 if bit == "stay" else 0)) + "|")
                rho0s, q0s, d0s = [], [], []
                for k in ks:
                    rows = data[(world, cap, k)]
                    r0 = next(r for r in rows if r["t"] == 0)
                    f, q, d, rho, kap = stats(r0, bit)
                    rho0s.append(rho)
                    q0s.append(q)
                    d0s.append(d)
                    line = (
                        f"| {k} | {f:.4f} | {q:.4f} | {d:.5f} | {rho:.4f} | {kap:.3f} |"
                    )
                    deep = [r for r in rows if r["t"] >= 1]
                    if deep:
                        m = merge(deep)
                        f, _, d, rho, kap = stats(m, bit)
                        line += f" {m['pairs'] / m['XN']:.4f} | {f:.4f} | {d:.5f} | {rho:.4f} | {kap:.3f} |"
                    else:
                        line += " - | - | - | - | - |"
                    if bit == "stay":
                        allrows = merge(rows)
                        tot = sum(allrows[f"stay{z}_dis"] for z in "ABCD")
                        for z in "ABCD":
                            line += (
                                f" {allrows[f'stay{z}_dis'] / tot:.4f} |"
                                if tot
                                else " - |"
                            )
                    print(line)
                print(
                    f"\nfits over k={ks[0]}..{ks[-1]}: rho_0 ~ {fit(ks, rho0s)}; q_0 ~ {fit(ks, q0s)}; "
                    f"D_0 ~ {fit(ks, d0s)}"
                )
                half = [i for i, k in enumerate(ks) if k >= 17]
                if len(half) >= 3:
                    hk = [ks[i] for i in half]
                    print(
                        f"fits over k={hk[0]}..{hk[-1]}: rho_0 ~ {fit(hk, [rho0s[i] for i in half])}; "
                        f"q_0 ~ {fit(hk, [q0s[i] for i in half])}"
                    )


if __name__ == "__main__":
    main()
