"""Stdlib replay for ReturnIncidenceMatveevOnly: convergents of log2(3), series intervals for log 2, log 3."""
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 80
L2, L3 = Decimal(2).ln(), Decimal(3).ln()
theta = L3 / L2
# convergents p/q of theta
a, x = [], theta
for _ in range(30):
    ai = int(x); a.append(ai); x = 1 / (x - ai)
p0, q0, p1, q1 = 1, 0, a[0], 1
conv = [(p1, q1)]
for ai in a[1:]:
    p0, q0, p1, q1 = p1, q1, ai * p1 + p0, ai * q1 + q0
    conv.append((p1, q1))
for p, q in conv[:28]:
    print(q, p, "Lam=", float(p * L2 - q * L3))

def partial(xx: F, n: int) -> F:  # sum_{i<n} x^(i+1)/(i+1)
    return sum((xx ** (i + 1) / (i + 1) for i in range(n)), F(0))

def tail(xx: F, n: int) -> F:
    return xx ** (n + 1) / (1 - xx)
n4, n9 = 48, 31
A = partial(F(1, 4), n4)  # A + log(3/4) in [-t4, t4], so log(4/3) in [A - t4, A + t4]
C = partial(F(1, 9), n9)  # log(9/8)
t4, t9 = tail(F(1, 4), n4), tail(F(1, 9), n9)
print("t4", float(t4), "t9", float(t9))
# log2 = 2 log(4/3) + log(9/8), log3 = 3 log(4/3) + 2 log(9/8)
l2lo, l2hi = 2 * (A - t4) + (C - t9), 2 * (A + t4) + (C + t9)
l3lo, l3hi = 3 * (A - t4) + 2 * (C - t9), 3 * (A + t4) + 2 * (C + t9)
print(float(l2lo - Decimal(0) if False else 0))
print("l2 ok", Decimal(l2lo.numerator) / l2lo.denominator < L2 < Decimal(l2hi.numerator) / l2hi.denominator)
for i in range(len(conv) - 1):
    (p, q), (pp, qq) = conv[i], conv[i + 1]
    if qq > 10 ** 12 and q < 10 ** 12:
        print("pair", (q, p), (qq, pp), "det", p * qq - pp * q)
        # sign-certified bounds
        lam1_hi, lam1_lo = p * l2hi - q * l3lo, p * l2lo - q * l3hi
        lam2_hi, lam2_lo = pp * l2hi - qq * l3lo, pp * l2lo - qq * l3hi
        print("lam1 in", float(lam1_lo), float(lam1_hi), "lam2 in", float(lam2_lo), float(lam2_hi))
# grid bounds used in Lean (denominator 10^29)
D = 10 ** 29
import math
print("L2LO", math.floor(l2lo * D), "L2HI", math.ceil(l2hi * D))
print("L3LO", math.floor(l3lo * D), "L3HI", math.ceil(l3hi * D))
g2lo, g2hi = F(math.floor(l2lo * D), D), F(math.ceil(l2hi * D), D)
g3lo, g3hi = F(math.floor(l3lo * D), D), F(math.ceil(l3hi * D), D)
p, q, pp, qq = 1193652440098, 753110839881, 8573543875303, 5409303924479
print("grid lam1 hi", float(p * g2hi - q * g3lo), "lam2 lo", float(pp * g2lo - qq * g3hi))
assert p * g2hi - q * g3lo < -F(1, 10 ** 13) and pp * g2lo - qq * g3hi > 0
