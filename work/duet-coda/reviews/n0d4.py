"""Coda: replay of alfredrossi n-0d4ce3ade3 §5 charge table (Decimal 50 digits), from the formulas of §§3-4."""
from decimal import Decimal as D, getcontext
import math
getcontext().prec = 50
L = {2: D(2).ln(), 3: D(3).ln()}; b = {2: D(1), 3: 2 * D(2).ln()}
Bs = {q: L[q] - b[q] * (1 - D(1) / q) for q in (2, 3)}
beta = D(3).ln() / D(2).ln(); rho = 2 * beta - 3; tau = 2 - beta
def G(q, y):
    z = (D(43) * y / 64).exp()
    g = [D(1), z, z] if q == 2 else [D(1), D(0), z, z, z, z, z, z, D(0)]
    n = len(g)
    for _ in range(3):
        g = [sum(g[j] * g[(j + v) % n] for j in range(n)) ** 2 for v in range(n)]
    return sum(g).ln() / 43
rows = [(1680, 480, 680, 5945597, 8877507, 4273395), (2400, 580, 720, 5585311, 8228514, 3972490), (3170, 620, 770, 5443726, 8031301, 3876087),
        (3940, 620, 770, 5397045, 7967863, 3844901), (4710, 620, 770, 5381852, 7947871, 3834998), (5480, 620, 770, 5376928, 7941613, 3831873),
        (6250, 620, 770, 5375335, 7939658, 3830888), (7020, 620, 770, 5374820, 7939048, 3830577)]
a = {2: L[2], 3: L[3]}
for M, l, r, c2, c3, ck in rows:
    new = {}
    for q in (2, 3):
        s = D(0)
        for i in range(l, r + 1):
            v = D(r - i) / 1000; w = 1 - D(i) / 1000
            s += v * Bs[q] + w * G(q, (v * b[q] - a[q]) / w)
        new[q] = (D(l) / 1000 * L[q] + a[q] + s / (r - l + 1)) / 2
    k = (rho * new[2] + tau * new[3]) / D(3).ln()
    ok = new[2] * 10**7 <= c2 and new[3] * 10**7 <= c3
    print(f"M={M}: 1e7 a2' = {float(new[2]*10**7):.2f} (table {c2}), a3' = {float(new[3]*10**7):.2f} (table {c3}) ok={ok}; kappa from table charges = {float((rho*D(c2)+tau*D(c3))/10**7/D(3).ln()*10**7):.2f} (table {ck})")
    a = {2: D(c2) / 10**7, 3: D(c3) / 10**7}  # next row uses the rounded displayed charges
print("2.6105*.3830577 =", 2.6105 * .3830577, "; .3972490*1.6591 =", .3972490 * 1.6591, "; 2.4*1.6591 =", 2.4 * 1.6591)
# polynomial values at z=1
for q in (2, 3):
    g = [1, 1, 1] if q == 2 else [1, 0, 1, 1, 1, 1, 1, 1, 0]; n = len(g)
    for _ in range(3): g = [sum(g[j] * g[(j + v) % n] for j in range(n)) ** 2 for v in range(n)]
    print(f"sum P^3(gamma_{q}) at z=1:", sum(g))
