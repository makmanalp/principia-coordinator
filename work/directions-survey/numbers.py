#!/usr/bin/env python3
"""Small exact / closed-form numbers quoted in SURVEY.md (Dingus90)."""
import math
h = lambda p: -p*math.log2(p) - (1-p)*math.log2(1-p)
g = 2/math.log2(4/3)
print("g = 2/log2(4/3) =", g, " 8g =", 8*g)
print("needed pending exponent 1 - 0.8807628241 =", 1-0.8807628241, " = log2(256/132.1564)/8 =", math.log2(256/132.1564)/8)
# fair-parity model: pending at clock c*L  <=>  odd share p > (1 - 1/c)/log2(3); exponent theta(c) = c*(1 - h(p)) bits per bit of scale
def theta(c):
    p = (1 - 1/c)/math.log2(3)
    return 0.0 if p <= 0.5 else c*(1 - h(p))
for c in (4.82, 5, 6, 7, 8, 10, 12, 14, 20, 30):
    print(f"c = {c}: theta = {theta(c):.4f}  (pending share ~ I^-theta; at I = 2^40: {2**(-40*theta(c)):.4f})")
lo, hi = g, 60
for _ in range(80):
    mid = (lo+hi)/2
    if theta(mid) < 0.1192371759: lo = mid
    else: hi = mid
print("c* with theta(c*) = 0.11924 (fair-parity model, unrestricted starts):", lo, " c*/g =", lo/g)
print("rate per step at c -> infinity: 1 - h(1/log2 3) =", 1 - h(1/math.log2(3)), " 2^-that =", 2**-(1 - h(1/math.log2(3))))
print("horizon-limited table: 256 * 0.96590655^8 =", 256*0.96590655**8)
print("Nashida exponent 3.5e-6 vs floor exponent 1: ratio", 1/3.5e-6)
# direction 2: is the owner Live in the sense of ThreeRow224Price.Live (= ThreeLowPairRank.Open and row 314)?
def open314(b):
    assert b % 288 == 82
    hh = (b-82)//288
    if (46+162*hh) % 64 == 0 or (56+216*hh) % 128 == 0: return False
    gg = 0
    while 4**(gg+11) <= 3*b:
        if 3*b >= 278 and (3*b-278) % 4**(gg+11) == 0:
            w = (3*b-278)//4**(gg+11)
            if (3**(gg+8)*w) % 32 == 19: return False
        gg += 1
    return True
for name, b in (("82", 82), ("S_4244(0)", 833545882162), ("S_4575(0)", 18796399847218), ("O_T3.1(0)", 23186861362)):
    print(name, "row 314:", b % 288 == 82, " Open (third disjunct of ThreeLowPairRank.Open):", open314(b) if b % 288 == 82 else None, " log2 =", round(math.log2(b), 2))
print("log2(S_4244(0)/82) =", math.log2(833545882162/82), " L^4 > 2^308 for L > 2^77")
