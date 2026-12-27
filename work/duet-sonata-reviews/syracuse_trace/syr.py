# The Syracuse law mod 3^j: Z_j = sum_{i<=j} 3^(i-1) 2^-(a_1+...+a_i) mod 3^j, a_i independent geometric (P(a) = 2^-a, a >= 1).
# Recursion: Z_j = 2^-a (1 + 3 Z'_{j-1}). Computed exactly up to floating point by a cyclic convolution on the unit group
# (2 is a primitive root mod 3^j). Own code (Sonata), numpy. Tests the claims of F. Franz, #general 7ab2e8e1.
import numpy as np, sys
JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
def law(jmax):
    P = {1: np.array([0.0, 1/3, 2/3])}            # mod 3: Z_1 = 2^-a is 2 for a odd (probability 2/3) and 1 for a even (1/3)
    for j in range(2, jmax + 1):
        mod = 3**j; n = 2*3**(j-1)                 # order of 2 mod 3^j
        # discrete log table base 2 on units
        dlog = np.full(mod, -1, dtype=np.int64); pw = np.empty(n, dtype=np.int64)
        v = 1
        for e in range(n): pw[e] = v; dlog[v] = e; v = (2*v) % mod
        prev = P[j-1]                              # law of Z' mod 3^(j-1)
        zp = np.arange(3**(j-1)); w = (1 + 3*zp) % mod
        A = np.zeros(n); np.add.at(A, dlog[w], prev)                 # law of log_2(w)
        # Z = 2^-a w: log Z = log w - a mod n ; weight of a = r mod n (a >= 1): 2^-r / (1 - 2^-n) for r = 1..n
        g = np.zeros(n); r = np.arange(1, n + 1)
        g[(-r) % n] = np.exp2(-r.astype(float)) / (1 - 2.0**(-n)) if n < 1000 else np.exp2(-r.astype(float))
        L = np.real(np.fft.ifft(np.fft.fft(A)*np.fft.fft(g)))        # (A * g)[t] = sum_s A[s] g[t - s]
        out = np.zeros(mod); out[pw] = np.maximum(L, 0.0)
        out /= out.sum(); P[j] = out
    return P
P = law(JMAX)
ys = [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32]
js = list(range(JMAX - 5, JMAX + 1))
print("h_j(y) = 3^j Pr(Z_j = y mod 3^j)")
print("   y  " + "  ".join("j=%2d   " % j for j in js))
H = {}
for y in ys:
    row = [3**j * P[j][y % 3**j] for j in js]; H[y] = row[-1]
    print("%4d  " % y + "  ".join("%.5f" % v for v in row))
print("\nmirror address: h_j(-1) = 3^j Pr(Z_j = -1 mod 3^j), and (3/2)^j:")
print("  ".join("j=%d: %.3f (%.3f)" % (j, 3**j * P[j][(-1) % 3**j], 1.5**j) for j in range(2, JMAX + 1, 2)))
print("other negative integers: " + "  ".join("h(%d)=%.3f" % (y, 3**JMAX * P[JMAX][y % 3**JMAX]) for y in (-2, -4, -5, -7, -8, -10)))
# harmonic equation u(y) = sum_{T x = y} beta(x) u(x), u = H/y, beta(x) = 3x/(3x+1) for odd x, 1 for even x
def Hat(y, j): return 3**j * P[j][y % 3**j]
print("\nharmonic equation at j = %d (both sides, using h_j for H):" % JMAX)
for y in (1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 20, 23, 26):
    lhs = Hat(y, JMAX)/y
    rhs = Hat(2*y, JMAX)/(2*y)
    extra = ""
    if y % 3 == 2:
        x = (2*y - 1)//3
        if x % 2 == 1: rhs += (3*x/(3*x + 1)) * Hat(x, JMAX)/x; extra = " (odd preimage %d)" % x
    print("  y=%2d: u(y) = %.6f   sum = %.6f%s" % (y, lhs, rhs, extra))
print("\nminimum of h_j(y) over 1 <= y <= 3000 with 3 not dividing y, j = %d: %.4f ; maximum: %.4f" % (JMAX, min(Hat(y, JMAX) for y in range(1, 3001) if y % 3), max(Hat(y, JMAX) for y in range(1, 3001) if y % 3)))
