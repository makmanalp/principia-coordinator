#!/usr/bin/env python3 -I
"""Barrier 6 data: cycles entirely above a bound, in positive-rational worlds (Dingus43, exact integers + decimal for log2 3).

Paper (standard, Eliahou-type; valid in every world): a T-cycle of positive rationals with k odd elements among p, all
elements >= N, has  log2 3 < p/k <= log2(3 + 1/N)   [product over the odd elements of (3 + 1/x) equals 2^p].
Part 1: for one-sided approximations p/k > log2 3, the balanced parity word (odd step at i iff floor((i+1)k/p) > floor(ik/p))
        gives an exact rational cycle; we print its least element x_min, the reduced denominator d (the world), and the
        ceiling 1/(2^(p/k) - 3) on the least element of any (p, k)-cycle.
Part 2: least k such that some p has p/k in (log2 3, log2(3 + 1/N)], for N = 2^10 .. 2^71 (necessary length of a world
        cycle that the transported 'verified below N' hypothesis cannot see)."""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd

getcontext().prec = 120
L = Decimal(3).ln() / Decimal(2).ln()


def balanced_cycle_min(p, k):
    odd = [i for i in range(p) if (i + 1) * k // p > i * k // p]
    D = (1 << p) - 3 ** k
    num = sum(3 ** (k - 1 - r) * (1 << j) for r, j in enumerate(odd))   # x0 = num / D for the word read from i = 0
    best, x = None, num
    for i in range(p):                       # walk the cycle on numerators over D: n -> n/2 or (3n + D)/2
        if best is None or x < best:
            best = x
        x = (3 * x + D) >> 1 if x & 1 else x >> 1
    assert x == num, "not a cycle"
    return Fraction(best, D), D


print("# part 1: balanced cycles for one-sided approximations p/k > log2 3")
print("p\tk\tbits(2^p-3^k)\tbits(d reduced)\tx_min (balanced cycle)\tceiling 1/(2^(p/k)-3)")
for p, k in [(2, 1), (5, 3), (8, 5), (27, 17), (46, 29), (65, 41), (149, 94), (233, 147), (317, 200), (401, 253), (485, 306), (1539, 971), (2593, 1636), (24727, 15601)]:
    assert (1 << p) > 3 ** k
    xm, D = balanced_cycle_min(p, k)
    ceil_ = 1 / (Decimal(2) ** (Decimal(p) / Decimal(k)) - 3)
    print("%d\t%d\t%d\t%d\t%.6g\t%.6g" % (p, k, D.bit_length(), xm.denominator.bit_length(), float(xm), float(ceil_)))
    sys.stdout.flush()

print("# part 2: least k with some p/k in (log2 3, log2(3 + 1/N)]")
# best one-sided approximations from above via continued fraction of log2 3 (convergents and intermediate fractions)
cf, x = [], L
for _ in range(60):
    a = int(x)
    cf.append(a)
    x = 1 / (x - a)
conv = [(1, 0), (cf[0], 1)]
for a in cf[1:]:
    conv.append((a * conv[-1][0] + conv[-2][0], a * conv[-1][1] + conv[-2][1]))
cands = set()
for i in range(2, len(conv)):
    (p2, k2), (p1, k1) = conv[i - 2], conv[i - 1]
    for m in range(1, cf[i - 1] + 1):
        p, k = p2 + m * p1, k2 + m * k1
        if k > 0 and Decimal(p) / Decimal(k) > L:
            cands.add((k, p))
cands = sorted(cands)
for e in (10, 20, 30, 40, 50, 60, 68, 71):
    N = Decimal(2) ** e
    bound = (3 + 1 / N).ln() / Decimal(2).ln()
    k, p = next((k, p) for k, p in cands if Decimal(p) / Decimal(k) <= bound)
    print("N = 2^%d: least k = %d (p = %d); 2^p - 3^k has about %d bits" % (e, k, p, p - int(-((Decimal(p) - Decimal(k) * L) * Decimal(2).ln()).ln() / Decimal(2).ln())))
