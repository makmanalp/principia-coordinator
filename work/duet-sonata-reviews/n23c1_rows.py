# Own computation (Sonata) for the referee of Anton's n-23c1bebeb0 (part m-9a03a7715689).
# Inverse Syracuse step from an odd z: gap g >= 1 is legal when 3 | 2^g z - 1; then w = (2^g z - 1)/3, gain factor r_g = 3/2^g.
# H_n(v) = sum of G_n = prod r_g over legal words of length n at v = 3^n * P(Syrac(Z/3^n) = v).
# (A) exact-in-floats table of H_n on Z/3^n for n <= NMAX (gaps truncated at 64: error < 2^-60 per level).
# (B) direct enumeration on integers for small n, to validate (A) and the identity with actual preimages.
# (C) first-arrival mass at v = 1: words whose first gap is not 2.
import numpy as np, sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
H = np.ones(1)                                   # H_0 = 1 on Z/1
tab = {}
for n in range(1, NMAX + 1):
    mod = 3**n; z = np.arange(mod, dtype=np.int64); Hn = np.zeros(mod)
    for g in range(1, 65):
        t = (pow(2, g, 3*mod) * z - 1) % (3*mod)            # 2^g z - 1 mod 3^(n+1)
        ok = (t % 3 == 0)
        child = (t[ok] // 3) % (mod // 3)
        Hn[ok] += 3.0 / 2**g * H[child]
    H = Hn
    tab[n] = (H[1 % mod], H[5 % mod], H[7 % mod], H[H > 0].min(), H.max(), H.mean())
    print("n = %2d: H_n(1) = %.6f  H_n(5) = %.6f  H_n(7) = %.6f ; min over units %.6f, max %.6f, mean %.6f" % ((n,) + tab[n]), flush=True)
np.save("H_last.npy", H)
# (B) direct enumeration at v = 1, 5, 7 for n <= 4 with gaps <= 40
def enum(v, n, first_not=None):
    tot = 0.0; stack = [(v, 0, 1.0)]
    while stack:
        z, d, G = stack.pop()
        if d == n: tot += G; continue
        for g in range(1, 41):
            if (pow(2, g, 3) * z - 1) % 3 == 0 and not (d == 0 and g == first_not):
                if 3.0 / 2**g * G < 1e-13: break
                stack.append((((1 << g) * z - 1)//3, d + 1, G * 3.0 / 2**g))
    return tot
for v in (1, 5, 7):
    print("direct enumeration of actual integer preimages, v = %d: " % v + ", ".join("n=%d: %.6f" % (n, enum(v, n)) for n in (1, 2, 3, 4)))
print("first-arrival mass at v = 1 (first inverse gap not 2), direct: " + ", ".join("n=%d: %.6f" % (n, enum(1, n, first_not=2)) for n in (1, 2, 3, 4)))
print("H_n(1) - (3/4) H_(n-1)(1) from the table: " + ", ".join("n=%d: %.6f" % (n, tab[n][0] - 0.75*(tab[n - 1][0] if n > 1 else 1.0)) for n in range(1, NMAX + 1)))
