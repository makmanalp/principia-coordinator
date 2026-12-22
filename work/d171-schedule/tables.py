#!/usr/bin/env python3
"""tables.py: markdown tables from vguard.py JSON lines (Dingus171).  Usage: tables.py out1.jsonl [out2.jsonl ...]"""

from __future__ import annotations

import json
import math
import sys


def main() -> None:
    rows: list[dict] = []
    for path in sys.argv[1:]:
        with open(path) as fh:
            rows += [json.loads(line) for line in fh if line.strip()]
    rows.sort(key=lambda r: r["j"])
    print("### 3n+1 stay label, cap 3*2^j (a = %d)\n" % rows[0]["a"])
    print(
        "| j | d | bin | guarded | W unguarded | W guarded | V guarded | sqrt(j)*V | early part | late part | W@3j unguarded |"
    )
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        q = r["rows"]
        s = q["stay@3"]
        print(
            f"| {r['j']} | {r['d']} | {r['w']} | {r['guarded']:.3f} | {s['Wu']:.5f} | {s['Wg']:.6f} | {s['Vg']:.6f} | "
            f"{math.sqrt(r['j']) * s['Vg']:.4f} | {q['early']['Wg']:.6f} | {q['late']['Wg']:.6f} ({q['late']['nWg']}) | "
            f"{q['stay@3j']['Wu']:.6f} |"
        )
    print("\n### Controls, guarded, cap 3*2^j: sqrt(j)*W, sqrt(j)*V, V/W\n")
    names = ("ray5/stay", "ray20/stay", "swap/stay", "plant5/cyc", "S20/cyc", "N92/cyc")
    print("| j | " + " | ".join(names) + " |")
    print("|---|" + "---|" * len(names))
    for r in rows:
        sj = math.sqrt(r["j"])
        cells = []
        for nm in names:
            s = r["rows"][nm]
            cells.append(
                f"{sj * s['Wg']:.3f}, {sj * s['Vg']:.3f}, {s['Vg'] / s['Wg']:.2f}"
            )
        print(f"| {r['j']} | " + " | ".join(cells) + " |")
    print(
        "\n### Density law: kappa = W_guarded / (rho (1 - rho)) over the seam labels\n"
    )
    print(
        "| j | labels | rho range | kappa min | kappa max | sqrt(j)*kappa (median) | stay@3: W/(delta(1-delta)), delta |"
    )
    print("|---|---|---|---|---|---|---|")
    for r in rows:
        ks = []
        rhos = []
        for nm, s in r["rows"].items():
            if nm.startswith("hit") or nm in names:
                rho = s["ones_g"]
                if 0 < rho < 1 and s["nWg"] >= 200:
                    ks.append(s["Wg"] / (rho * (1 - rho)))
                    rhos.append(rho)
        ks.sort()
        s = r["rows"]["stay@3"]
        dl = 1 - s["ones_g"]
        ratio = s["Wg"] / (dl * (1 - dl)) if dl > 0 else float("nan")
        print(
            f"| {r['j']} | {len(ks)} | {min(rhos):.4f}-{max(rhos):.4f} | {ks[0]:.3f} | {ks[-1]:.3f} | "
            f"{math.sqrt(r['j']) * ks[len(ks) // 2]:.2f} | {ratio:.2f}, {dl:.2e} |"
        )
    print(
        "\n### Single-arm densities (unguarded): exit above 3*2^j at any step / after step j-4\n"
    )
    print("| j | exit any | late exit | late exit, guarded arms |")
    print("|---|---|---|---|")
    for r in rows:
        q = r["rows"]
        print(
            f"| {r['j']} | {1 - q['stay@3']['ones_u']:.5f} | {q['late']['ones_u']:.6f} | {q['late']['ones_g']:.6f} |"
        )


if __name__ == "__main__":
    main()
