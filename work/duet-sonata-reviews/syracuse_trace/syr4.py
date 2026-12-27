import sys
sys.argv = ["syr.py", "14"]
import numpy as np
exec(open("syr.py").read().split("P = law(JMAX)")[0])
P = law(14)
print("conditional floor: minimum over unit residues a mod 3^n of h_n(a)/h_m(a mod 3^m)")
print("  n\\m " + " ".join("%6d" % m for m in range(1, 14)))
overall = (9.0, None)
for n in (6, 8, 10, 12, 13, 14):
    row = []
    idx = np.arange(3**n); units = idx % 3 != 0
    hn = 3**n * P[n]
    for m in range(1, 14):
        if m >= n: row.append("     -"); continue
        hm = 3**m * P[m][idx % 3**m]
        r = (hn[units]/hm[units]).min(); row.append("%6.4f" % r)
        if r < overall[0]: overall = (r, (n, m))
    print("  %2d  " % n + " ".join(row))
print("smallest ratio found: %.5f at (n, m) = %s" % overall)
# where is the minimum for n = 14, m = 1 and m = 7 ?
n = 14; idx = np.arange(3**n); hn = 3**n*P[n]
for m in (1, 7, 13):
    hm = 3**m * P[m][idx % 3**m]; ratio = np.where(idx % 3 != 0, hn/np.maximum(hm, 1e-300), 9.0); a = int(ratio.argmin())
    print("n = 14, m = %d: minimum at a = %d (as a signed residue %d), h_n = %.5f, h_m = %.5f" % (m, a, a if a < 3**n//2 else a - 3**n, hn[a], hm[a]))
