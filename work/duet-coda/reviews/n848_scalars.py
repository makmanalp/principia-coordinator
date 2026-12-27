"""Coda: scalar checks for alfredrossi n-8480a4ceaf §§2-3 (stdlib, Decimal at 120 digits)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 120
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
a, b, c, d = 103768467013, 65470613321, 10439860591, 6586818670
print("cb-ad =", c * b - a * d)
print("a/b < log2 3:", Dm(a) / b < ln3 / ln2)
print("(c ln2-d ln3)/d > 1/(3*2^71):", (c * ln2 - d * ln3) / d > 1 / (Dm(3) * 2 ** 71), "| ratio", (c * ln2 - d * ln3) / d * 3 * 2 ** 71)
print("((a+c)ln2-(b+d)ln3)/(b+d) > 1/(3*2^72):", ((a + c) * ln2 - (b + d) * ln3) / (b + d) > 1 / (Dm(3) * 2 ** 72))
print("b+d =", b + d, "> 2^36:", b + d > 2 ** 36, "; 2b+d =", 2 * b + d, "> 2^37:", 2 * b + d > 2 ** 37, "; ln2 < .694:", ln2 < Dm("0.694"))
A = [9088]
for _ in range(55): A.append(519 * A[-1] // 500)
print("A_18, A_19, A_55 =", A[18], A[19], A[55])
lo74, hi74 = 2 ** 71, 2 ** 74
prev_u = None; ok_cover = ok_ineq = True; minratio = None
for j, Aj in enumerate(A):
    T = Aj * 2 ** 60; N = 2 ** 36 if j < 19 else 2 ** 37; W = 4 * N
    lo = -(-1000 * T // 4438); hi = 1000 * T // 4272  # ceil / floor of the m-range
    l, u = max(lo, lo74), min(hi, hi74)
    if j == 0 and l != lo74: ok_cover = False
    if prev_u is not None and l > prev_u + 1: ok_cover = False
    if j >= 19 and l < 2 ** 72: ok_cover = False
    prev_u = u
    lhs = (694 * 12 * l + 1000 * N * N) * (T + W); rhs = 12000 * N * l * W
    if not lhs < rhs: ok_ineq = False
    r = Dm(rhs) / Dm(lhs); minratio = r if minratio is None else min(minratio, r)
    if not (4 * T >= 0 and T + W <= 8 * l and T >= 4 * u): ok_cover = ok_cover  # interior check below
print("cover ok:", ok_cover and prev_u >= hi74, "| last u =", prev_u, ">= 2^74:", prev_u >= hi74)
print("gap inequality all rows:", ok_ineq, "| min rhs/lhs =", f"{float(minratio):.6f}")
# interior: [T, T+W) inside [4m, 8m] for every eligible m in the row
bad = 0
for j, Aj in enumerate(A):
    T = Aj * 2 ** 60; N = 2 ** 36 if j < 19 else 2 ** 37; W = 4 * N
    l = max(-(-1000 * T // 4438), lo74); u = min(1000 * T // 4272, hi74)
    if not (4 * u <= T and T + W <= 8 * l): bad += 1
print("test interval interior to [4m,8m] for all rows:", bad == 0)
# clock margins (3)
B = [-29,-27,-26,-24,-23,-21,-19,-18,-16,-15,-13,-11,-10,-8,-7,-5,-4,-2,0,1,3,4,6,8,9,11,12,14,15,17,19,20,22,23,25,27,28]
okc = True; worst_lo = worst_hi = None
for idx, Bi in enumerate(B):
    i = idx - 18
    v_lo = Dm("4.271999") * Dm(3) ** i / Dm(2) ** Bi; v_hi = Dm("4.439") * Dm(3) ** i / Dm(2) ** Bi
    if not (v_lo > 4 and v_hi < 8): okc = False
    worst_lo = v_lo if worst_lo is None else min(worst_lo, v_lo); worst_hi = v_hi if worst_hi is None else max(worst_hi, v_hi)
print("clock margins i=-18..18:", okc, f"| min lower {float(worst_lo):.6f} > 4, max upper {float(worst_hi):.6f} < 8")
# multiplier bounds: y/m in [T/u, (T+W)/l], times (1-18/(3m), 1+36/(3m))
mx = mn = None
for j, Aj in enumerate(A):
    T = Aj * 2 ** 60; N = 2 ** 36 if j < 19 else 2 ** 37; W = 4 * N
    l = max(-(-1000 * T // 4438), lo74); u = min(1000 * T // 4272, hi74)
    lo_m = Dm(T) / u * (1 - Dm(18) / (3 * Dm(l))); hi_m = Dm(T + W) / l * (1 + Dm(36) / (3 * Dm(l)))
    mn = lo_m if mn is None else min(mn, lo_m); mx = hi_m if mx is None else max(mx, hi_m)
print(f"multiplier range over rows: ({float(mn):.7f}, {float(mx):.7f}) inside (4.271999, 4.439): {mn > Dm('4.271999') and mx < Dm('4.439')}")
