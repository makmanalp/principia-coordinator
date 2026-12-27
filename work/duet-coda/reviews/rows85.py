"""Coda: rows, Farey period bounds, widths and clock checks for alfredrossi bcd36cd0 (Decimal 150 digits).
Writes rows.txt (A v) and dbounds.txt (i Dmin Dmax for i=0..150)."""
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
from math import isqrt
getcontext().prec = 150
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
Q = 3 ** 18
def kfarey(l):
    ls, lk, rs, rk = 1, 1, 2, 1
    while True:
        s, k = ls + rs, lk + rk
        if s * ln2 < k * ln3: ls, lk = s, k            # mediant below log2 3
        elif 3000 * l * (s * ln2 - k * ln3) > 731 * k: rs, rk = s, k
        else: return k, (ls, lk), (rs, rk)
A = [98]
while True:
    A.append(4438 * A[-1] // 4272)
    if 1000 * A[-1] * 2 ** 42 * Q // 4438 > 2 ** 85: A.pop(); break
rows = []; prev_u = None; okcov = True; vcount = {}
for j, a in enumerate(A):
    T = a * 2 ** 42 * Q
    lo = -(-1000 * T // 4438); hi = 1000 * T // 4272
    l, u = max(lo, 2 ** 75), min(hi, 2 ** 85)
    if l > u: continue
    if prev_u is None and l != 2 ** 75: okcov = False
    if prev_u is not None and l > prev_u + 1: okcov = False
    prev_u = u
    k, _, _ = kfarey(l)
    N = min(k, isqrt(8 * l))
    v = next((v for v in range(39, 45) if (694 * 12 * l + 1000 * N * N) * (T + 2 ** v) < 12000 * N * l * 2 ** v), None)
    if v is None: print("NO WIDTH at row", j, a); continue
    W = 2 ** v
    c1 = 1000 * (T + W) * (3 * l + 150) < 4439 * l * (3 * l - 150)
    c2 = Fr(4272) * (1 - Fr(150, 3 * l)) > Fr(4271999, 1000000)
    c3 = 4 * u <= T and T + W <= 8 * l
    if not (c1 and c2 and c3): print("CHECK FAIL row", j, a, c1, c2, c3)
    vcount[v] = vcount.get(v, 0) + 1
    rows.append((a, v))
print("rows:", len(rows), "first/last A:", rows[0][0], rows[-1][0], "| cover to 2^85:", okcov and prev_u >= 2 ** 85)
print("width counts by v:", dict(sorted(vcount.items())))
k, L, R = kfarey(2 ** 85); print("at l=2^85: left", L, "right", R, "| K >=", L[1] + R[1], " S >=", L[0] + R[0])
open("rows.txt", "w").write("".join(f"{a} {v}\n" for a, v in rows))
# exact D bounds: 4271*3^i < 8000*2^D and 1000*2^D < 4439*3^i
with open("dbounds.txt", "w") as fh:
    for i in range(151):
        Ds = [D for D in range(0, 260) if 4271 * 3 ** i < 8000 * 2 ** D and 1000 * 2 ** D < 4439 * 3 ** i]
        fh.write(f"{i} {min(Ds)} {max(Ds)}\n")
        if i in (25, 37, 49): print(f"i={i}: D in [{min(Ds)}, {max(Ds)}]")
print("max allowed D through 25:", max(int(x.split()[2]) for x in open("dbounds.txt").read().splitlines()[:26]))
