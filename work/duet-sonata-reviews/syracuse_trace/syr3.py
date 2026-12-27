import sys
sys.argv = ["syr.py", "14"]
import numpy as np
exec(open("syr.py").read().split("P = law(JMAX)")[0])
P = law(14)
print("distribution of h_m(b) = 3^m Pr(Z_m = b) over ALL unit residues b mod 3^m:")
print("  m    minimum     0.1% quantile   1% quantile   10% quantile   median    maximum    fraction below 0.05")
for m in range(2, 15):
    mod = 3**m; idx = np.arange(mod); units = idx % 3 != 0
    h = mod * P[m][units]
    qs = np.quantile(h, [0.001, 0.01, 0.1, 0.5])
    print(" %2d   %.6f    %.5f         %.5f       %.5f        %.4f    %8.2f    %.5f" % (m, h.min(), qs[0], qs[1], qs[2], qs[3], h.max(), float((h < 0.05).mean())))
def h(num, den, j):
    mod = 3**j; y = (num * pow(den, -1, mod)) % mod
    return mod * P[j][y]
print("\n3x+5 world, target 1 (residue 1/5): h_j(1/5), h_j(-1/5), and the share of the negative preimage -1 in the recursion at 1")
for j in (8, 10, 12, 14):
    tot = h(1, 5, j); neg = 1.5*h(-1, 5, j-1); loop = 0.375*h(1, 5, j-1); nine = (3/32)*h(9, 5, j-1)
    print("  j=%2d: h(1/5) = %.4f ; (3/2) h_{j-1}(-1/5) = %.4f ; (3/8) h_{j-1}(1/5) = %.4f ; (3/32) h_{j-1}(9/5) = %.4f ; h_j(-1/5) = %.4f" % (j, tot, neg, loop, nine, h(-1, 5, j)))
