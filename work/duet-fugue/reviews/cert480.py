"""Independent replay of the 3-alphabet certificate in n-9915898d63 §1/§3 (stdlib, 60-digit Decimal)."""
from decimal import Decimal as D, getcontext
from itertools import product
import math
getcontext().prec = 60

def alphabet(es, two_ok):
    vals = set()
    for H in product(*[(0, 1, 2) if j in two_ok else (0, 1) for j in range(len(es))]):
        if any(H[j + 1] > H[j] + es[j] - 1 for j in range(len(es) - 1)):
            continue
        B, Z, l = 0, 0, len(es)
        for j in range(l):
            Z += 3 ** (l - 1 - j) * 2 ** B * 2 ** (2 - H[j])
            B += es[j]
        vals.add(Z)
    return vals

A8 = alphabet((2, 1, 2), {1})
A30 = alphabet((2, 1, 2, 1, 2), {1, 3})
A2 = alphabet((1, 2), set())
print("len3:", sorted(A8), "len5 size", len(A30), "len2:", sorted(A2))

data = {
 8: ([116,92,76,98,74,58,62,46],[129707,120293,120293,129707,120293,120293,129707,129707],
     [354,384,384,354,384,384,354,354],{1:33306,2:444514,3:1920600,8:87828927}),
 30: ([1684,1492,1364,1468,1276,1148,1324,1132,1004,1036,908,1522,1330,1202,1306,1114,986,1162,970,842,874,746,1198,1006,878,1054,862,734,766,638],
      [36107,33904,34156,33960,31415,31700,33503,31039,31460,27813,33443,35543,34151,33983,32113,31945,31658,33495,32012,31781,34648,34185,31973,33755,33318,35986,34090,33908,36680,36277],
      [342,362,357,364,385,381,368,389,384,405,370,350,358,359,383,380,383,370,379,380,355,357,383,370,375,353,365,366,339,342],
      {1:218,2:2797,3:12429,4:33321,5:72631,6:175041,8:552884,9:743389,11:1701117,12:2175568,30:82544774}),
 3: ([0,3,5],[333333]*3,[369]*3,{1:1395336,3:91627987}),
}
print("alphabet match: 8", set(data[8][0]) == A8, " 30", set(data[30][0]) == A30, " 3", set(data[3][0]) == {(20 - z) // 2 for z in A2})

LN2 = D(2).ln()
def lg(x): return x.ln() / LN2
res = {}
for k, (R, q, a, f) in data.items():
    r = {}
    for x in R:
        for y in R:
            r[y - x] = r.get(y - x, 0) + 1
    fsum = sum(f[r[s]] for s in r)
    Q = {y: D(qy) / D(sum(q)) for y, qy in zip(R, q)}
    F = {s: D(f[r[s]]) / D(fsum) for s in r}
    umax = vmax = D(-10**9)
    for i, x in enumerate(R):
        ai = D(a[i]) / 1000
        b = [int((D(10) ** 10 * (Q[y].ln() * (1 - ai) + F[y - x].ln() * 2 * ai).exp()).to_integral_value(rounding="ROUND_FLOOR")) for y in R]
        tot = sum(b)
        P = [D(bj) / tot for bj in b]
        u = sum(p * lg(p / Q[y]) for p, y in zip(P, R))
        v = sum(p * lg(p * p / (Q[y] * F[y - x] ** 2)) for p, y in zip(P, R))
        umax, vmax = max(umax, u), max(vmax, v)
    res[k] = (umax, vmax)
    print(f"size {k}: sum q={sum(q)} sum diff masses={fsum} distinct diffs={len(r)} max u={float(umax):.6f} max v={float(vmax):.6f}")

beta = math.log2(3)
for bb in (1.58496, 1.58497, beta):
    w8, w30, w3 = 9 * bb / 2 - 7, 4 - 5 * bb / 2, 1 - bb / 2
    U = (w8 * float(res[8][0]) + w30 * float(res[30][0]) + w3 * float(res[3][0])) / bb
    V = (w8 * float(res[8][1]) + w30 * float(res[30][1]) + w3 * float(res[3][1])) / bb
    print(f"beta={bb}: U coef {U:.6f}  V coef {V:.6f}")
