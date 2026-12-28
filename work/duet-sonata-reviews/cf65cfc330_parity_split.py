# Own replay (Sonata) of the checks in F. Franz's n-cf65cfc330 (parity split and binary-word selection on the ceiling graph).
# Payment sites as in 8dce2e2c66_residue_discrepancy.py: first exterior site, or the entrance 4 of the retained cycle.
import sys, math
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
src = open("8dce2e2c66_residue_discrepancy.py").read().split('p = payments(16)')[0]
exec(src)
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
# ---- (a) parity split
print("(a) N, even share at the home label 4, ||L_even - (3/4) L||_2 / N, ||L_odd - (1/4) L||_2 / N, (log N)^-2")
for r in (7, 8, 9, 10, 11):
    N = 4**r; pay = payments(N); x = np.arange(1, N + 1)
    sel = pay > 0; sites, inv = np.unique(pay[sel], return_inverse=True); xs = x[sel]
    tot = np.bincount(inv, minlength=len(sites)).astype(float); ev = np.bincount(inv[xs % 2 == 0], minlength=len(sites)).astype(float)
    h = sites == 4
    print("   4^%d  %.6f  %.6f  %.6f  %.5f" % (r, ev[h][0]/tot[h][0], np.sqrt(((ev - .75*tot)**2).sum())/N, np.sqrt((((tot - ev) - .25*tot)**2).sum())/N, 1/math.log(N)**2), flush=True)
# ---- (b) the integer check at N = 32768
N = 32768; pay = payments(N)
cut = set(); worst = 0; lowviol = 0; cases = 0
for j in range(1, 10):
    for u in range(2**j):
        # shortcut word of u: values T^i u and odd moves
        vals = [u]; odd = []
        for i in range(j): odd.append(vals[-1] & 1); vals.append(T(vals[-1]))
        o = sum(odd); oi = [sum(odd[i:]) for i in range(j + 1)]
        B = math.floor(N * min(Fr(3**oi[i], (1 if i == 0 else 2) * 2**(j - i)) for i in range(j + 1)))
        cut.add(B)
        xs = np.arange(u if u else 2**j, N + 1, 2**j)                 # positive starts x = u mod 2^j
        px = pay[xs - 1]
        for s in range(9):
            b0 = ((s - u) * pow(2**j, -1, 9)) % 9
            q = 3**(o + 2); rcls = (vals[j] + 3**o * b0) % q
            A = Counter(px[(xs % 9 == s) & (px > 0)].tolist())
            ys = np.arange(rcls if rcls else q, B + 1, q)
            Lc = Counter(pay[ys - 1][pay[ys - 1] > 0].tolist()) if len(ys) else Counter()
            cases += 1
            for z in set(A) | set(Lc):
                dlt = A[z] - Lc[z]
                if dlt < 0: lowviol += 1
                worst = max(worst, dlt)
print("(b) N = 32768: words %d (note: 1022), cases (word, class mod 9) %d, distinct cutoffs B %d (note: 28), violations of A - L >= 0: %d, largest A - L: %d (note: 4; bound 2j + 1 <= 19)"
      % (sum(2**j for j in range(1, 10)), cases, len(cut), lowviol, worst))
