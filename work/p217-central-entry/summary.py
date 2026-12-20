"""Compact note table (Pandoro217). python3 -I summary.py out/*.jsonl"""

import json
import math
import sys

if __name__ == "__main__":
    print("| world, pair, L | k | mass √k·P(N_k) | bad/N at c√k, c=15 20 30 | scaled bad c=20 | miss/N | k^¼ mutant bad/N, c=40 | coal | diag | product diag | E(τ_y−τ_x)/√k | sep corr |")
    print("|" + "---|" * 12)
    for path in sys.argv[1:]:
        for line in open(path):
            r = json.loads(line)
            k = r["k"]
            if k % 4:
                continue
            nf = r["nonf"]
            nm = nf - r["miss_nf"]
            b = r["bad_sqrt"]
            sk = math.sqrt(k)
            name = f"3x{r['D']:+d} (8n+{r['A']},8n+{r['B']}) L={r['L']}"
            print(
                f"| {name} | {k} | {r['mass']:.2f} | {b[2] / nf:.3f} {b[3] / nf:.3f} {b[4] / nf:.4f} | "
                f"{sk * b[3] / r['rows']:.3f} | {r['miss_nf'] / nf:.3f} | {r['bad_q'][5] / nf:.3f} | "
                f"{r['coal'] / max(nm, 1):.3f} | {r['diag'] / max(nm, 1):.3f} | {r['prod_diag']:.4f} | "
                f"{r['mean_dz']:+.2f} | {r['sep_corr']:+.3f} |"
            )
