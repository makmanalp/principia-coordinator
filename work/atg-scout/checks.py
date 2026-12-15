#!/usr/bin/env python3
"""Sanity checks for work/atg-scout (Dingus119). stdlib only, exact integers where it matters.
1. Convergents p/q of log2(3): exponent mu_q with |log2 3 - p/q| = q^(-mu_q); cycle cap n_min < k/(3*Lambda).
2. Trivial-lap control: r laps of 1->2->1 give a nondegenerate (r+2)-term zero-sum tuple of {2,3}-units.
3. World control: the same tuple shape for known cycles of 3x-1 and 3x+5 (min n, k, K, Lambda bound).
"""
from decimal import Decimal, getcontext
from fractions import Fraction
from math import log, log2, gcd

getcontext().prec = 700
x = Decimal(3).ln() / Decimal(2).ln()

def cf(x, n):
    out = []
    for _ in range(n):
        a = int(x)
        out.append(a)
        x = 1 / (x - a)
    return out

terms = cf(x, 300)
print("1. log2(3) partial quotients, first 40:", terms[:40])
print("   max partial quotient among first 300:", max(terms[1:]), "at index", terms.index(max(terms[1:])))
p0, q0, p1, q1 = 1, 0, terms[0], 1
rows = []
worst = (0, None)
for i, a in enumerate(terms[1:], start=1):
    p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
    if q1 > 10**250:
        break
    if q1 < 2:
        continue
    err = abs(x - Decimal(p1) / Decimal(q1))
    mu = float(-err.ln() / Decimal(q1).ln())
    if q1 > 100 and mu > worst[0]:
        worst = (mu, q1)
    # K/k = p1/q1 above log2 3 <=> a positive-cycle candidate ratio
    if Decimal(p1) / Decimal(q1) > x:
        lam = float((Decimal(p1) * Decimal(2).ln() - Decimal(q1) * Decimal(3).ln()))
        if lam > 0:
            cap = q1 / (3 * lam) if lam > 1e-300 else float('inf')
            rows.append((q1, p1, mu, lam, cap))
print("   largest exponent mu_q over convergents with q > 100 (q < 1e250): %.4f at q = %s" % (worst[0], str(worst[1])[:30]))
print("   upper convergents K/k: k, mu_k, Lambda=K ln2-k ln3, cap n_min<k/(3 Lambda), log_k(cap)")
for q1, p1, mu, lam, cap in rows[:14]:
    if q1 < 10**18:
        print("   k=%d K=%d mu=%.3f Lambda=%.3e cap=%.3e log_k cap=%.3f" % (q1, p1, mu, lam, cap, log(cap) / log(q1) if q1 > 1 else 0))

print("2. trivial-lap control")
for r in (1, 2, 5, 20, 60):
    tup = [4**r, -3**r] + [-(3**(r - 1 - i)) * 4**i for i in range(r)]
    assert sum(tup) == 0
    g = 0
    for t in tup:
        g = gcd(g, abs(t))
    assert g == 1
    # nondegenerate: all terms but the first are negative, so a vanishing subsum must be the whole tuple
    assert all(t < 0 for t in tup[1:])
    rad = 6
    print("   r=%d terms=%d max=4^%d rad=6 quality log(max)/log(rad)=%.2f ; forces C(n,eps) >= 4^(n-2)/6^(1+eps) unless the point is exceptional" % (r, len(tup), r, r * log(4) / log(6)))

print("3. cycles in other worlds: x -> x/2 or (3x+d)/2")
def cycles(d, lim=3000, steps=4000):
    seen = {}
    out = []
    for s in range(1, lim, 2):
        y = s
        path = []
        pos = {}
        for _ in range(steps):
            if y in pos:
                cyc = path[pos[y]:]
                m = min(cyc)
                if m not in seen:
                    seen[m] = 1
                    k = sum(1 for v in cyc if v % 2)
                    out.append((m, k, len(cyc)))
                break
            pos[y] = len(path)
            path.append(y)
            y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
    return sorted(out)
for d in (1, -1, 5):
    if d == -1:
        # 3x-1 on positives
        cs = cycles(-1)
    else:
        cs = cycles(d)
    for m, k, K in cs:
        lam = K * log(2) - k * log(3)
        # sum over odd elements of log(1+d/(3x)) = Lambda
        print("   d=%+d min=%d k=%d K=%d Lambda=%.4f  k|d|/(3 min)=%.4f  K/k=%.4f" % (d, m, k, K, lam, k * abs(d) / (3 * m), K / k))
