"""Coda: scalar checks for alfredrossi n-04519bfe33 (Decimal, 120 digits)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 120
ln2, ln3 = Dm(2).ln(), Dm(3).ln(); beta = ln3 / ln2
print("0 < 485/306 - beta < 1/200000:", 0 < Dm(485) / 306 - beta < Dm(1) / 200000, f"({float(Dm(485)/306-beta):.3e})")
print("305(1/200000+1/(3*2^75 ln2)) < .002:", 305 * (Dm(1) / 200000 + 1 / (3 * Dm(2) ** 75 * ln2)) < Dm("0.002"))
v = 1 / (2 * ln2) + Dm(2) / 306 + Dm("0.002"); print(f"1/(2ln2)+2/306+.002 = {float(v):.6f} < .731: {v < Dm('0.731')}")
a, b, c, d = 1193652440098, 753110839881, 217976794617, 137528045312
print("cb-ad =", c * b - a * d, "; a/b < beta:", Dm(a) / b < beta)
w = 3 * Dm(2) ** 75 * (c * ln2 - d * ln3) / d; print(f"3*2^75(c ln2 - d ln3)/d = {float(w):.6f} > .740: {w > Dm('0.740')}")
print("K >= b+d =", b + d, "; S >= a+c =", a + c)
A = [9088]
for _ in range(74): A.append(519 * A[-1] // 500)
print("A_56..A_74 =", A[56:75])
print("row 55 upper end:", 1000 * A[55] * 2 ** 60 // 4272, " row 56 lower end:", -(-1000 * A[56] * 2 ** 60 // 4438))
ok1 = ok2 = okint = True; prev_u = 1000 * A[55] * 2 ** 60 // 4272; okc = True; minr = None
N = 2 ** 37; W = 8 * N
for j in range(56, 75):
    T = A[j] * 2 ** 60
    l = max(-(-1000 * T // 4438), 2 ** 71); u = min(1000 * T // 4272, 2 ** 75)
    if l > prev_u + 1: okc = False
    prev_u = u
    if not (694 * 12 * l + 1000 * N * N) * (T + W) < 12000 * N * l * W: ok1 = False
    r = Dm(12000 * N * l * W) / Dm((694 * 12 * l + 1000 * N * N) * (T + W)); minr = r if minr is None else min(minr, r)
    if not 1000 * (T + W) * (3 * l + 36) < 4439 * l * 3 * l: ok2 = False
    if not (4 * u <= T and T + W <= 8 * l): okint = False
print("cover through 2^75:", okc and prev_u >= 2 ** 75, "| gap inequality:", ok1, f"(min ratio {float(minr):.4f})", "| upper clock margin:", ok2, "| interior:", okint)
print("W < 2^31 3^18:", W < 2 ** 31 * 3 ** 18)
