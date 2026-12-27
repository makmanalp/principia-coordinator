"""Coda: replay of the L multipliers (n-5f52419557 §4, reused at 'eight' in n-e870420755 §4). Exact rationals.
Units 12 (s=3) and 2 (s=2); column residues mod 2^{s+1}; input parity = residue bit 0, output parity = bit s.
Matrix entry [in][out] = sum over columns of (num/65536)^{-4}. Row choice by k = floor(12{u + j b0})."""
from fractions import Fraction as Fr
import math
b0 = Fr("1.58496250072115")
rows = {1: "66044 66583 66497 66370 66351 65973 65080 66079 65888", 3: "65939 66705 66626 66465 66127 66058 65065 65982 65903",
        5: "65868 66625 66742 66380 65855 66264 65290 65973 65870", 7: "66342 66934 67128 66681 65767 66480 66190 65634 65669",
        9: "66362 66987 67145 66640 65783 66413 66204 65612 65679", 10: "65563 65759 65515 64824 66420", 12: "65575 65773 65493 64823 66418"}
rows = {k: [int(x) for x in v.split()] for k, v in rows.items()}
cols = {12: (3, [3, 11, 1, 9, 13, 6, 14, 2, 12]), 2: (2, [5, 1, 2, 6, 4])}
OUT = {12: {3:0,11:1,1:0,9:1,13:0,6:0,14:1,2:0,12:0}, 2: {5:0,1:1,2:0,6:1,4:0}}
def unit_matrix(unit, row):
    s, res = cols[unit]; M = [[Fr(0)] * 2 for _ in range(2)]
    for rho, num in zip(res, rows[row]):
        M[rho & 1][OUT[unit][rho]] += Fr(65536, num) ** 4
    return M
def frac(x): return x - math.floor(x)
def return_units(u, length):
    e = [math.floor(u + (i + 1) * b0) - math.floor(u + i * b0) for i in range(length)]
    units = []; i = 0
    while i < length:
        if e[i] == 1: units.append((12, i)); i += 2
        else: units.append((2, i)); i += 1
    return e, units
a0 = 65 - 41 * b0; c0 = 53 * b0 - 84
v = [Fr(1000000), Fr(1241261)]
for length, u, claim in ((53, a0 / 2, (22748900000, 24)), (41, a0 + c0 / 2, (19856400000, 11))):
    e, units = return_units(u, length)
    assert e[0] == 1 and e[-1] == 2, (e[0], e[-1])
    mats = []
    for unit, j in units:
        k = math.floor(12 * frac(u + j * b0))
        row = min(9, 2 * k + 1) if unit == 12 else (10 if k < 6 else 12)
        mats.append(unit_matrix(unit, row))
    w = v[:]
    for M in reversed(mats):  # backward map: w_in = sum_out M[in][out] w_out
        w = [M[0][0] * w[0] + M[0][1] * w[1], M[1][0] * w[0] + M[1][1] * w[1]]
    mult = max(w[0] / v[0], w[1] / v[1])
    bound = claim[0] * 2 ** claim[1]
    print(f"return {length}: units {len(units)} ({sum(1 for x in units if x[0]==12)} of 12), sup ratio = {float(mult):.6e}, log3 = {math.log(mult, 3):.5f}; claimed <= {bound:.6e}: {mult <= bound}; ratios {float(w[0]/v[0]):.5e}, {float(w[1]/v[1]):.5e}")
