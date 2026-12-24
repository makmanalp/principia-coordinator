"""Recompute the numerical constants of n-6214f3a8d6 (sections 1, 2, 5) and their margins. Stdlib.
Pandoro411, 24 Dec 2026. Run: python3 -I consts.py
"""

from fractions import Fraction as F
from math import log, log2


def h2(d: float) -> float:
    return -d * log2(d) - (1 - d) * log2(1 - d)


A, gam = 3.001, 3 / 32
print("== polynomial range: s exists iff As<gamma and d(1-s)<1  <=>  d < A/(A-gamma)")
print("   section 1 (gamma=1): d < A/(A-1); e.g. A=2 ->", 2 / (2 - 1), "; A=3.001 ->", 3.001 / 2.001)
dmax = A / (A - gam)
print(f"   section 5: gamma/A = {gam / A:.7f}, d_max = A/(A-gamma) = {dmax:.7f}; note's d = 1.032 (margin {dmax - 1.032:.2e})")
s, d = 0.0311, 1.032
print(f"   s=.0311: As = {A * s:.7f} (< {gam} : {A * s < gam}, margin {gam - A * s:.3e}); d(1-s) = {d * (1 - s):.7f} (<1: {d * (1 - s) < 1}, margin {1 - d * (1 - s):.3e})")
# exact rational check
print("   exact: 3001*311 < 3/32*1e7 :", F(3001, 1000) * F(311, 10000) < F(3, 32), "; 1032*9689 < 1e7 :", F(1032, 1000) * F(9689, 10000) < 1)
print("== Fourier count exponent: 3.001*r + (3/32)(1-r), r = .31165")
r = 0.31165
e = 3.001 * r + gam * (1 - r)
print(f"   = {e:.7f} < .9998 : {e < .9998}; margin to 1: {1 - e:.2e}")
print("   exact:", F(3001, 1000) * F(31165, 100000) + F(3, 32) * (1 - F(31165, 100000)), "<", F(9998, 10000), F(3001, 1000) * F(31165, 100000) + F(3, 32) * (1 - F(31165, 100000)) < F(9998, 10000))
print("== window loss O((H+1)(J+1)): exponent 3/32 + 9/10 =", gam + 0.9, "< 1")
print("== activity entropy")
thr = gam * log2(3) / A
print(f"   (3/32) log2(3) / 3.001 = {thr:.6f}; h2(.0048)+.0048 = {h2(.0048) + .0048:.6f} (< .049: {h2(.0048) + .0048 < .049}; .049 < thr: {.049 < thr})")
lo, hi = 1e-6, 0.3
for _ in range(200):
    mid = (lo + hi) / 2
    if h2(mid) + mid < thr:
        lo = mid
    else:
        hi = mid
print(f"   delta* (h2+delta = threshold) = {lo:.6f}; 2 delta* = {2 * lo:.6f} vs claimed .0096")
print("   note's integer check 625^5000 2^24 < 3^24 622^4976 2^245 :", 625**5000 * 2**24 < 3**24 * 622**4976 * 2**245, "; 3^125 > 2^198:", 3**125 > 2**198)
# where entropy argument starts working: log2(H-n+1) > log2(n+1) + n (h2(.0048)+.0048), H = K^{3/32}, n ~ 3.001 log3 K + 2
for lk in (1e3, 3e3, 1e4, 3e4, 1e5, 1e6):
    n = int(A * lk / log2(3) + log2(4) / log2(3)) + 1
    lhs = gam * lk + log2(1 - (n - 1) * 2 ** (-gam * lk))  # log2(H - n + 1), H = 2^{gam lk}
    rhs = log2(n + 1) + n * (h2(.0048) + .0048)
    print(f"   log2 K = {lk:g}: log2(H-n+1) = {lhs:.1f}, rhs = {rhs:.1f}, works: {lhs > rhs}")
print("== prices")
print("   3.8 = 2*12/5 - 1 :", 2 * 12 / 5 - 1, "; .0096*3.8/2 =", .0096 * 3.8 / 2, "> .018")
print("   case limit 1: I >> q^1.6 (m/K)^2 >> q^2 needs m^1.6 >> K^2, i.e. m >> K^1.25; have m >> K^2.4")
print("== onsets of the deletion step (4) at the section-5 parameters")
# Euler-product log for Sigma = first n primes, s = .0311, L-th power: L * sum -log2(1-p^-s)
def primes(n):
    lim = 3_000_000
    sv = bytearray([1]) * lim
    sv[0] = sv[1] = 0
    for i in range(2, int(lim**0.5) + 1):
        if sv[i]:
            sv[i * i :: i] = bytearray(len(range(i * i, lim, i)))
    return [i for i in range(lim) if sv[i]][:n]
ps = primes(200000)
for lk in (1e3, 1e5, 1e8):
    pass
cum = 0.0
cums = []
for i, p in enumerate(ps):
    cum += -log2(1 - p ** -s)
    cums.append(cum)
for k in (10, 100, 1000, 10000, 100000, 200000):
    print(f"   n={k} primes: sum -log2(1-p^-s) = {cums[k-1]:.1f}  (ratio to n^(1-s) = {cums[k-1] / k ** (1 - s):.3f})")
# requirement per window length L (L>=2): L * E(n) < (gamma - A s) log2 K with n = (log2 K)^1.032 (use asymptotic E(n) ~ c1 n^(1-s))
c1 = cums[-1] / len(ps) ** (1 - s)
margin = gam - A * s
for L in (2, 10, 100):
    # solve L c1 x^{d(1-s)} = margin x for x = log2 K:  x^{1 - d(1-s)} = L c1 / margin
    ex = 1 - d * (1 - s)
    x_log10 = log(L * c1 / margin, 10) / ex
    print(f"   L={L}: need log2 K > 10^{x_log10:.0f}  (exponent gap 1-d(1-s) = {ex:.3e})")
print("   same with no deletion beyond (log K)^1 and s = gamma/(2A):")
s2 = gam / (2 * A)
c2 = sum(-log2(1 - p ** -s2) for p in ps) / len(ps) ** (1 - s2)
print(f"   s2 = {s2:.5f}, c(s2) at n=2e5: {c2:.3f}")
for L in (2, 10, 100):
    x_log10 = log(L * c2 / (gam - A * s2), 10) / s2
    print(f"   L={L}: need log2 K > 10^{x_log10:.0f}")
