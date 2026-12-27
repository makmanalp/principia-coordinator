"""Coda: L multipliers for n-e870420755 §3/§4 (unit weights, clipping removes residues 3, 11 at restricted 12-units)."""
import math
from fractions import Fraction as Fr
exec(open('Lmult2.py').read().split('a0 = 65')[0])
a0 = 65 - 41 * b0; c0 = 53 * b0 - 84
v = [Fr(1000000), Fr(1196040)]
def mat(unit, restricted):
    s, res = cols[unit]; M = [[Fr(0)] * 2 for _ in range(2)]
    for rho in res:
        if restricted and unit == 12 and rho in (3, 11): continue
        M[rho & 1][OUT[unit][rho]] += 1
    return M
claims = {"W": (33739800000, 20, 34.6847), "V": (27087100000, 8, 26.9136), "W+": (20047500000, 21, 34.8418)}
for name, length, u, free in (("W", 53, a0 / 2, {0, 12}), ("V", 41, a0 + c0 / 2, {0, 12}), ("W+", 53, a0 / 2, {0, 12, 24})):
    e, units = return_units(u, length)
    starts12 = [j for (un, j) in units if un == 12]
    mats = [mat(un, un == 12 and j not in free) for (un, j) in units]
    w = v[:]
    for M in reversed(mats): w = [M[0][0] * w[0] + M[0][1] * w[1], M[1][0] * w[0] + M[1][1] * w[1]]
    mult = max(w[0] / v[0], w[1] / v[1]); m, ex, lg = claims[name]
    print(f"{name}: 12-units start at {starts12[:4]}..., sup ratio {float(mult):.6e} (log3 {math.log(mult,3):.5f}); claimed <= {m*2**ex:.6e} (log3 < {lg}): {mult <= m*2**ex}")
