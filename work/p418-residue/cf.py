"""Pandoro418: continued-fraction checks for n-981bf06d26.

(1) theta = (log2 3 - 1)/2: upper convergents R/K with 10^10 <= K <= 10^15; K*Lambda = 2 ln2 K (R - K theta).
(2) project bounds K*Lambda >= 1/G for every positive gap S ln2 - K ln3 (S integer), K in the four ranges:
    by Legendre, K*Lambda < ln2/2 forces S/K to be a convergent of log2 3 (maybe unreduced), so it suffices to scan
    upper convergents p/k (k <= 10^2000) and their multiples qk in range.
(3) floors of s*alpha, s <= 66, agree at alpha = .29248 and .29249.
Decimal at 4400 digits; stdlib only.
"""

from __future__ import annotations

from decimal import Decimal, getcontext

getcontext().prec = 4400
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
L = LN3 / LN2


def convergents(x: Decimal, kmax: int):
    h0, h1, k0, k1 = 0, 1, 1, 0
    y = x
    while True:
        a = int(y)
        h0, h1 = h1, a * h1 + h0
        k0, k1 = k1, a * k1 + k0
        if k1 > kmax:
            return
        yield h1, k1
        frac = y - a
        if frac == 0:
            return
        y = 1 / frac


theta = (L - 1) / 2
print("(1) upper convergents of theta=(log2 3-1)/2 with 1e10<=K<=1e15:")
mins = []
for R, K in convergents(theta, 10**15):
    if K >= 10**10 and Decimal(R) / K > theta:
        kl = 2 * LN2 * K * (R - K * theta)
        mins.append(kl)
        print(f"   K={K} R={R} K*Lambda={float(kl):.6f}")
print(f"   min K*Lambda = {float(min(mins)):.6f} (claimed > .2667; needed >= 1/4)")

ranges = [(10, 15, 10), (15, 20, 17), (20, 40, 84), (40, 2000, 8000)]
ups = [(p, k) for p, k in convergents(L, 10**2000) if Decimal(p) / k > L]
print(f"(2) upper convergents of log2 3 with k <= 1e2000: {len(ups)}")
for a, b, G in ranges:
    lo, hi = 10**a, 10**b
    best = None
    for p, k in ups:
        if k > hi:
            break
        q = max(1, -(-lo // k))
        K = q * k
        if K > hi:
            continue
        kl = K * (q * p * LN2 - K * LN3)
        if best is None or kl < best[0]:
            best = (kl, k, q)
    kl, k, q = best
    ok = kl >= Decimal(1) / G or kl >= LN2 / 2
    print(f"   10^{a}..10^{b}: min K*Lambda over convergent candidates = {float(kl):.6g} (k~10^{len(str(k))-1}, q={q}); "
          f"1/G = {1/G:.6g}; bound holds: {ok}")

print("(3) floors s*alpha, s<=66, same at both ends:",
      all((s * 29248) // 100000 == (s * 29249) // 100000 for s in range(67)),
      "| first s where they differ:", next(s for s in range(1, 10**6) if (s * 29248) // 100000 != (s * 29249) // 100000))
print("    true theta =", str(theta)[:12], "in bracket:", Decimal("0.29248") < theta < Decimal("0.29249"))
