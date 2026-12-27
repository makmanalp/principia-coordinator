"""Coda: independent replay of the cheap finite claims in n-ccc442e8c5 (stdlib only)."""
import math
from fractions import Fraction as Fr

def clock(r, length):
    return [(1054 * (i + 1) + r) // 665 - (1054 * i + r) // 665 for i in range(length)]

L, S = clock(0, 359), clock(1, 306)
print("L len/sum", len(L), sum(L), " S len/sum", len(S), sum(S), " slope 1054/665 =", 1054 / 665, "beta", math.log2(3))
rows = {"LSLS": "LSLS", "SLSL": "SLSL", "SSLS": "SSLS", "LSSL": "LSSL", "SLSS": "SLSS"}
words = {"L": L, "S": S}
for name in rows:
    bs = sum((words[ch] for ch in name), [])
    n = len(bs)
    x = y = z = 1
    for b in bs[: n - 1]:
        x, y, z = (x, x + y, x + y + z) if b == 1 else (x + y, x + y + z, x + y + z)
    tot = x + y + z
    print(f"{name}: n={n}  log3(single-word count)/n = {math.log(tot, 3) / n:.5f}  (< .708: {math.log(tot, 3) / n < .708})")
# group lengths
print("group n range:", 4 * 1277, 4 * 1330)
# multiplicity
print("8(n+1) at n=5320:", 8 * 5321, " 3^(.0019*5108) =", 3 ** (.0019 * 5108), " ok:", 8 * 5321 < 3 ** (.0019 * 5108))
print("marked U exponent 4*.4261 + 4*.0019 =", 4 * .4261 + 4 * .0019)
# score margin
l = lambda p: .4261 + (.708 - .4261) * p
c = lambda p: 1.712 + (1.979 - 1.712) * p
z0 = (2 * l(.52) + c(.52)) / 6
lhs = 1.00001 * (z0 + .00005 + 2 * math.log(2, 3) / 5108)
print(f"z0 = {z0:.6f}  margin lhs = {lhs:.6f} < .4997: {lhs < .4997}")
# break-even protected fraction p* where the margin hits .5 (the needed threshold for o(K) with m < K^2)
for p in (0.50, 0.52, 0.53, 0.54, 0.55):
    z = (2 * l(p) + c(p)) / 6
    print(f"  p={p}: 1.00001*(z+...) = {1.00001 * (z + .00005 + 2 * math.log(2, 3) / 5108):.6f}")
