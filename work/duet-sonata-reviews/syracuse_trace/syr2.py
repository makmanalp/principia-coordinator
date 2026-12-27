import sys
sys.argv = ["syr.py", "14"]
import numpy as np
exec(open("syr.py").read().split("P = law(JMAX)")[0])
P = law(14)
def h(num, den, j):
    mod = 3**j; y = (num * pow(den, -1, mod)) % mod
    return mod * P[j][y]
print("h_j(1) for j = 6..14: " + " ".join("%.4f" % h(1, 1, j) for j in range(6, 15)))
print("exact recursion check at y = 1, j = 14: h_j(1) = sum_a 3 2^-a h_{j-1}((2^a - 1)/3):  %.6f vs %.6f" % (h(1, 1, 14), sum(3*2.0**-a * h((2**a - 1)//3, 1, 13) for a in range(2, 60, 2))))
print("\nmirror cycles (negative integers), h_j for j = 8, 10, 12, 14, and the cycle multiplier 3^K/2^S:")
for name, y, mult in (("-1", -1, 3/2), ("-5", -5, 9/8), ("-7", -7, 9/8), ("-17", -17, 3**7/2**11), ("-25", -25, 3**7/2**11)):
    print("  y = %4s: %s   multiplier per lap %.4f" % (name, " ".join("%9.3f" % h(y, 1, j) for j in (8, 10, 12, 14)), mult))
print("\npositive rational cycle points with denominator 5 (integer cycles of 3x+5 divided by 5):")
for num in (19, 31, 49, 23, 37, 29, 187, 347):
    print("  y = %3d/5: %s" % (num, " ".join("%8.4f" % h(num, 5, j) for j in (8, 10, 12, 14))))
print("\npositive integers for comparison: " + " ; ".join("h(%d): %s" % (y, " ".join("%.3f" % h(y, 1, j) for j in (8, 10, 12, 14))) for y in (1, 5, 7, 17)))
