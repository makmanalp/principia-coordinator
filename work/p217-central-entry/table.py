"""Tables for the central-entry audit (Pandoro217). python3 -I table.py out/*.jsonl"""

import json
import math
import sys

GAMMA = math.log2(3)
D0 = 2 - GAMMA
THETA = GAMMA / D0
P_COAL_MODEL = 1 - (1 + THETA) ** -0.5  # coalescing BM model, h_k Rayleigh, remaining time theta*k
ABSDZ_MODEL = THETA * math.sqrt(math.pi)  # E|tau_y - tau_x| / sqrt(k) in the same model


def quantile(hist: list[int], lo: int, q: float) -> int:
    tot = sum(hist)
    acc = 0
    for i, h in enumerate(hist):
        acc += h
        if acc >= q * tot:
            return lo + i
    return lo + len(hist) - 1


def row(r: dict) -> str:
    k, rows, nonf = r["k"], r["rows"], r["nonf"]
    sk = math.sqrt(k)
    lo, t_l = r["lo"], r["tL"]
    nm = nonf - r["miss_nf"]

    def z(v: int) -> float:
        return (v - t_l) / sk

    qx = [z(quantile(r["hx"], lo, q)) for q in (0.05, 0.5, 0.95)]
    qy = [z(quantile(r["hy"], lo, q)) for q in (0.05, 0.5, 0.95)]
    qu = [z(quantile(r["ux"], lo, q)) for q in (0.05, 0.5, 0.95)]
    bs = [sk * b / rows for b in r["bad_sqrt"]]  # scaled (mu_k) bad mass
    bq = [b / nonf for b in r["bad_q"]]  # mutant radius, fraction of nonfused rows
    coal = r["coal"] / nm if nm else 0.0
    diag = r["diag"] / nm if nm else 0.0
    return (
        f"| {k} | {r['mass']:.3f} | {r['miss_nf'] / max(nonf, 1):.3f} | "
        + " ".join(f"{v:.3f}" for v in (bs[1], bs[2], bs[3], bs[4]))
        + " | "
        + " ".join(f"{v:.2f}" for v in (bq[1], bq[3], bq[5]))
        + f" | {qu[0]:+.1f} {qu[1]:+.1f} {qu[2]:+.1f} | {qx[0]:+.1f} {qx[1]:+.1f} {qx[2]:+.1f} | "
        f"{qy[0]:+.1f} {qy[1]:+.1f} {qy[2]:+.1f} | {coal:.3f} {diag:.3f} {r['prod_diag']:.4f} | "
        f"{r['mean_dz']:+.2f} {r['mean_absdz']:.2f} | {r['sep_corr']:+.3f} |"
    )


HEAD = (
    "| k | mass √k·P(N_k) | miss/N | scaled bad mass, radius c√k, c=10 15 20 30 | "
    "mutant c·k^¼ bad/N, c=10 20 40 | z uncond 5/50/95% | z_x on N | z_y on N | "
    "coal diag prod | mean dz, E|dz| | sep corr |\n|" + "---|" * 12
)

if __name__ == "__main__":
    print(f"model: p_coal(inf) = {P_COAL_MODEL:.4f}, E|dz|(inf) = {ABSDZ_MODEL:.3f}, theta = {THETA:.4f}\n")
    for path in sys.argv[1:]:
        lines = [json.loads(v) for v in open(path)]
        if not lines:
            continue
        r0 = lines[0]
        print(f"### 3x{r0['D']:+d}, pair (8n+{r0['A']}, 8n+{r0['B']}), L = {r0['L']}  ({path})\n")
        print(HEAD)
        for r in lines:
            print(row(r))
        print()
