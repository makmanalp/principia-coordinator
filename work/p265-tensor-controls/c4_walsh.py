"""Construction 4 (walsh.md): law (1) for the labels of the cycle-side and escape-side controls.

Pandoro265, 21 Dec 2026.  From the note's statement (1) only.  For the one-point plant S20 (T(20):=9), the ray
ray20 (T(20*2^a) := 20*2^(a+1)), N92, plant5 and ray5, "fails to reach 1" equals [real T-orbit visits u]
for u = 20, 20, 92, 5, 5: a label invariant on every real edge above the cutoff u, which is the note's
hypothesis.  So S20 (a cycle world) and ray20 (an escape world) have the SAME label, hence the same E D and
E[qD] at every K.  Here we only measure the two quantities of (1) at beta = 1/2 (a = 1), where (1) predicts
E D -> P and n E[qD] -> P/pi, n = b/nu, nu = (2 - log2 3)/2, P = rho(1 - rho).
Exhaustive over [X, 2X), X = 2^K, bins of size B = 2^(K/2), bin weight 1/v.
"""

from __future__ import annotations

import math
import sys


def labels(u: int, top: int) -> bytearray:
    lab = bytearray(top)
    for n in range(3, top):
        y = n
        while True:
            if y == u:
                lab[n] = 1
                break
            y = y >> 1 if y % 2 == 0 else (3 * y + 1) >> 1
            if y < n:
                lab[n] = lab[y]
                break
    return lab


def measure(lab: bytearray, K: int) -> tuple[float, float, float, float]:
    X, b = 1 << K, K // 2
    B = 1 << b
    nu = (2 - math.log2(3)) / 2
    n = b / nu
    sw = sED = sEqD = srho = 0.0
    for v in range(X, 2 * X, B):
        w = 1.0 / v
        N1 = sum(lab[v : v + B])
        N0 = B - N1
        # q(x) = +1 if x mod 4 in {0,3} else -1
        qs1 = qs0 = 0
        for x in range(v, v + B):
            qq = 1 if x % 4 in (0, 3) else -1
            if lab[x]:
                qs1 += qq
            else:
                qs0 += qq
        sw += w
        srho += w * N1 / B
        sED += w * 2 * N1 * N0 / B**2
        sEqD += w * (qs1 * N0 + qs0 * N1) / B**2
    rho = srho / sw
    P = rho * (1 - rho)
    return rho, sED / sw / P, n * (sEqD / sw) / (P / math.pi), n


def main() -> None:
    Ks = [int(k) for k in sys.argv[1:]] or [12, 14, 16, 18, 20]
    out = ["== Construction 4: (1) at beta = 1/2 for labels 'visits u' (ratios to the predicted limits; 1.0 = law (1))",
           "   u=20 is the label of BOTH S20 (cycle world) and ray20 (escape world); u=5 of plant5 and ray5; u=92 of N92"]
    top = 2 << max(Ks)
    for u in (5, 20, 92):
        lab = labels(u, top)
        for K in Ks:
            rho, rED, rEqD, n = measure(lab, K)
            out.append(f"  u={u:3d} K={K:2d}: rho={rho:.4f}  E D / P = {rED:.4f}   n E[qD] / (P/pi) = {rEqD:.4f}   (n = {n:.1f})")
    print("\n".join(out))


if __name__ == "__main__":
    main()
