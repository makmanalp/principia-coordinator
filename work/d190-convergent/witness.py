"""Exact convexity certificates for admissible two-level words at a shape.

usage: python3 -I witness.py K S band[,band..] seeds [quantities]
band: a float (steered weighted walk, see twolevel.greedy_word) or 'free' (uniform admissible word).
Prints one row per word: exact counts of ranks with E < 0 / E = 0 / D <= 0 (E, D = second and first
rank differences of Y; exact integers, all laps closed), switch count in rank order, window count P(n0).
"""
from __future__ import annotations

import math
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from twolevel import Shape


def main() -> None:
    K, S = int(sys.argv[1]), int(sys.argv[2])
    bands = [None if b == "free" else float(b) for b in sys.argv[3].split(",")]
    seeds = int(sys.argv[4])
    sh = Shape(K, S)
    lam = sh.lam
    T = (2 / 3) * (math.log(2) + 1 / K) / abs(lam)
    n0 = math.ceil(math.log(T + 1, 3))
    u = sh.u
    line = f"shape K={K} S={S} sign={'+' if lam > 0 else '-'} Lambda={lam:.4e} K^1.4|Lam|={K**1.4*abs(lam):.3f} u={u} T={T:.1f} n0={n0} need P<{(K - n0) / (n0 + 2):.0f}"
    if lam > 0:
        theta = math.exp((math.log(2) - u * lam) / K)
        bstar = (theta - 1) ** 2 * K / (2 * theta * math.log(2) * math.expm1(lam))
        line += f" beta*={bstar:.2f}"
    print(line, flush=True)
    print("band seed adm  E<0  E=0  D<=0 closed  switches/K  P(n0)/ends  P(n0+3)  F=1share  topF1rank  beta[min,max]  sec", flush=True)
    for band in bands:
        for seed in range(seeds):
            t0 = time.time()
            f = sh.greedy_word(seed, band)
            adm = sh.admissible(f)
            cert = sh.certificate(f)
            ez, en, eok, _ = cert["E"]
            dz, dn, dok, _ = cert["D"]
            sw = sh.switches(f)
            p0, ends = sh.window_count(f, n0)
            p3, _ = sh.window_count(f, n0 + 3)
            F = sh.by_rank(f)
            top1 = max(r for r in range(K) if F[r] == 1)
            bmin, bmax = sh.beta_range(f)
            print(
                f"{'free' if band is None else band} {seed} {adm} {en} {ez} {dz + dn} {eok and dok and cert['Y'][2]} "
                f"{sw / K:.4f} {p0}/{ends} {p3} {F.count(1) / K:.3f} {K - 1 - top1} [{bmin:.2f},{bmax:.2f}] {time.time() - t0:.1f}",
                flush=True,
            )


if __name__ == "__main__":
    main()
