"""Full Lemma 1 at small P (generic even weights): exact partial fractions, formula (3.2),
integer B_1, B_2, a, and numeric agreement M I_j = B_j + a log(.)."""
from fractions import Fraction as Fr
from math import comb, lcm
import sys, decimal as dm
sys.path.insert(0, "<repo>/work/p439-eric-outline")
from lemma12 import pmul, run, vp
dm.getcontext().prec = 250
D = dm.Decimal

def check(P, r):
    Nn = [1]
    for (c, e) in zip((1176, 1200, 1225), r):
        for _ in range(e): Nn = pmul(Nn, [c, -70, 1])
    den = [1]
    for _ in range(P + 1): den = pmul(den, [0, 1])
    for _ in range(P + 1): den = pmul(den, [70, -1])
    # polynomial division
    rem = Nn[:]; V = [0] * (len(Nn) - len(den) + 1)
    for k in range(len(V) - 1, -1, -1):
        q = Fr(rem[k + len(den) - 1], den[-1]); assert q.denominator == 1
        V[k] = int(q)
        for i, dcoef in enumerate(den): rem[k + i] -= V[k] * dcoef
    assert len(V) - 1 == P - 2
    A, out, dens_ok, A1_41, signs_ok, h = run(P, r)
    # (3.2) directly
    ok32 = all(A[P + 1 - k] == sum(Fr(Nn[j] * comb(P + k - j, k - j), 70 ** (P + 1 + k - j)) for j in range(k + 1)) for k in range(P + 1))
    # identity F = V + sum A_l (x^-l + (70-x)^-l) at a rational point
    x = Fr(37, 1)
    Fx = Fr(sum(c * x ** i for i, c in enumerate(Nn))) / (x ** (P + 1) * (70 - x) ** (P + 1))
    rhs = sum(c * x ** i for i, c in enumerate(V)) + sum(A[l] * (x ** -l + (70 - x) ** -l) for l in A)
    # Q from the valuation table
    tab = {2: 1, 3: 0, 5: 1, 7: 1}
    Q = 1
    for p, (pred, act) in out.items(): Q *= p ** max(0, -pred - tab[p])
    Dl = lcm(*range(1, P + 1)); M = 70 * Dl * Q
    def prim_rational(a, b):
        s = sum(Fr(c, i + 1) * (Fr(b) ** (i + 1) - Fr(a) ** (i + 1)) for i, c in enumerate(V))
        for l in A:
            if l == 1: continue
            # int x^-l + (70-x)^-l = -x^{1-l}/(l-1) + (70-x)^{1-l}/(l-1)
            F_ = lambda t: (-Fr(t) ** (1 - l) + Fr(70 - t) ** (1 - l)) / (l - 1)
            s += A[l] * (F_(b) - F_(a))
        return s
    B1 = M * prim_rational(35, 40); B2 = M * prim_rational(40, 42); a = M * A[1]
    # numeric I_j by composite Simpson in Decimal
    def Fdec(t):
        num = 1
        for (c, e) in zip((1176, 1200, 1225), r): num *= (t * t - 70 * t + c) ** e
        return num / (t * (70 - t)) ** (P + 1)
    def simpson(a_, b_, n=4000):
        hh = (D(b_) - D(a_)) / n
        s = Fdec(D(a_)) + Fdec(D(b_))
        for i in range(1, n): s += (4 if i % 2 else 2) * Fdec(D(a_) + i * hh)
        return s * hh / 3
    I1, I2 = simpson(35, 40), simpson(40, 42)
    L43 = (D(4) / 3).ln(); L98 = (D(9) / 8).ln()
    def dec(fr): return D(fr.numerator) / D(fr.denominator)
    print(f"P={P} r={r}: V in Z[x] deg {len(V)-1}; (3.2) ok: {ok32}; F identity at x=37: {Fx == rhs}")
    print(f"   Q = {Q}; B1 integer: {B1.denominator == 1}, B2 integer: {B2.denominator == 1}, a integer: {a.denominator == 1}, a>0: {a > 0}")
    print(f"   M I1 - (B1 + a log4/3) = {D(M)*I1 - (dec(B1) + dec(a)*L43):.3e}  (M I1 = {D(M)*I1:.6e})")
    print(f"   M I2 - (B2 + a log9/8) = {D(M)*I2 - (dec(B2) + dec(a)*L98):.3e}  (M I2 = {D(M)*I2:.6e})")
    # least Q? check whether dropping one factor of 2 or 3 breaks integrality of some A_l term
    for p in (2, 3):
        if Q % p == 0:
            Qm = Q // p
            bad = [l for l in A if (70 * Qm * A[l] / Fr(840) ** (l - 1)).denominator != 1]
            print(f"   with Q/{p}: 70 Q A_l/840^(l-1) fails for {len(bad)} l (e.g. l={bad[:3]})")

check(12, (6, 6, 6))
check(20, (8, 10, 12))
check(24, (10, 12, 14))
