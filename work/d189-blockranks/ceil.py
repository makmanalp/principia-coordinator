"""Ceilings for R-row block certificates (closed forms; floats for display,
the comparison 79^... is exact in the note's inequality form).
w_R  = word entropy per date of the a-priori R-row language (trits),
wi_R = the same for R independent uniform rows.
Any certificate with R-2 residue constraints per date has coefficient
>= max(alpha*w, (1+alpha)*w - (R-2)), so alpha* <= min(1/w, (R-1-w)/w)."""
from __future__ import annotations

import math

a = math.log2(3)
t12, t1 = 2 - a, 2 * a - 3  # 12-units and single 2s per date


def l3(x: float) -> float:
    return math.log(x, 3)


print(" R   w_R(a priori)  alpha_max   w_R(iid uniform)  alpha_max")
for R in range(2, 8):
    w = t12 * l3(3**R - 2) + t1 * l3(2**R - 1)
    wi = t12 * (R - 3 ** (1 - R)) + t1 * (R - 2 ** (1 - R)) * l3(2)
    row = []
    for x in (w, wi):
        row.append(min(1 / x, (R - 1 - x) / x))
    print(f" {R}   {w:.6f}      {row[0]:.6f}    {wi:.6f}         {row[1]:.6f}")
# exact form of the R=4 a-priori ceiling at any block: alpha*log3 Z >= (1+alpha) log3 W - 2l
for l, W in ((5, 79**2 * 15), (7, 79**3 * 15)):
    print(f"l={l}: W={W}, 3^(2l)={3**(2*l)}, (1+a)log3W-2l at a=3/8: {(1.375)*l3(W)-2*l:.6f}; at 0.45: {1.45*l3(W)-2*l:.6f}")
