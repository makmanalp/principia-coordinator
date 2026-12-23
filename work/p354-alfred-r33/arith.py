"""Pandoro354: exact/decimal checks of the constants in part 33 (n-2f84355760). Written from the statement."""
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as Fr
getcontext().prec = 450
ln2, ln3 = Dc(2).ln(), Dc(3).ln()
beta = ln3 / ln2
def ok(name: str, cond: bool, info: str = "") -> None:
    print(f"{'OK ' if cond else 'FAIL'} {name} {info}")

K0 = Dc(10) ** 10
# (A) ratio step
r = (Dc(2) / 3) * (6 + Dc(16) / K0**2)
ok("P/m<4.01", r < Dc("4.01"), str(r))
lam_bound = K0 / (3 * (2 * (K0 - 1) / Dc("3.01")))
ok("Lambda<=K/(3m)<0.51 (m>=2(K-1)/3.01)", lam_bound < Dc("0.51"), str(lam_bound))
ok("4.01 e^0.51 < 8", Dc("4.01") * Dc("0.51").exp() < 8, str(Dc("4.01") * Dc("0.51").exp()))
c = ln2 - Dc(2) / 3
for K in [K0, Dc(10) ** 50, Dc(10) ** 200]:
    lhs = 6 * (c / K).exp(); rhs = 6 + Dc(16) / K**2
    ok(f"6exp((ln2-2/3)/K)>6+16/K^2 at K=1e{len(str(int(K)))-1}", lhs > rhs, f"margin*K={(lhs-rhs)*K:.6f}")
# threshold K where it starts to hold: 6c/K > 16/K^2 roughly K>16/(6c)
print("   crossover K approx", 16 / (6 * c))
# (B) path-count constants
U, V = Dc("2.753"), Dc("4.304")
A = lambda a, cc: (2*a + cc, a + cc)
B = lambda a, cc: (3*a + 3*cc, a + 2*cc)
nrm = lambda a, cc: Fr(a) + Fr(13, 10) * Fr(cc)
for nm, Mp, bd in [("A", A, Fr("2.753")), ("B", B, Fr("4.304"))]:
    for ray in [(7, 3), (3, 2)]:
        im = Mp(*ray)
        g = nrm(*im) / nrm(*ray)
        ok(f"{nm} ray {ray}: growth {float(g):.5f} <= {float(bd)}", g <= bd)
        rr = Fr(im[1], im[0])
        ok(f"{nm} ray {ray} -> c/a={rr} in [3/7,2/3]", Fr(3, 7) <= rr <= Fr(2, 3))
ok("V/U^2<1", V / U**2 < 1, str(V / U**2))
ok("U^172 V^414 < 3^709", Fr("2.753")**172 * Fr("4.304")**414 < Fr(3)**709)
R = Dc(3) ** Dc("0.709")
ok("R<2.18", R < Dc("2.18"), str(R))
# first block coverage
ok("first block '2': (3,2) norm 5.6 <= 2.31U", nrm(3, 2) <= Fr("2.31") * Fr("2.753"), str(float(Fr("2.31") * Fr("2.753"))))
ok("first block '12': (6,3) norm 9.9 <= 2.31V", nrm(6, 3) <= Fr("2.31") * Fr("4.304"), str(float(Fr("2.31") * Fr("4.304"))))
# constants after substituting k >= 0.414n-1-f
for f in (0, 1):
    const = Dc("2.31") * (2 + f) * (U * U / V) ** (1 + f) / U**f
    ok(f"constant f={f} <= 9", const <= 9, str(const))
ok("0.172 + 2*0.414 = 1 (exponent bookkeeping)", Dc("0.172") + 2 * Dc("0.414") == 1)
# n+2 < 1.3 ln K for largest n with 18(n+1)R^n <= K
import math
for e in [10, 11, 15, 20, 50, 100, 200]:
    K = 10 ** e
    n = 0
    Rf = 3 ** 0.709
    while 18 * (n + 2) * Rf ** (n + 1) <= K:
        n += 1
    lnK = e * math.log(10)
    ok(f"K=1e{e}: n={n}, n+2<1.3lnK ({1.3*lnK:.1f}) and 18R(n+2)<52lnK", n + 2 < 1.3 * lnK and 18 * 2.18 * (n + 2) < 52 * lnK)
ok("291/709 > 0.41", Fr(291, 709) > Fr(41, 100), str(float(Fr(291, 709))))
Lam = 12 * (52 * (K0.ln()) / K0) ** Dc("0.41")
ok("Lambda bound at K=1e10 < 0.019", Lam < Dc("0.019"), str(Lam))
Klam = K0 * ((Lam / K0).exp() - 1)
ok("K*lambda < 0.020", Klam < Dc("0.020"), str(Klam))
C = 1 / (2 * ln2)
err = (C / 4 + Dc("0.251") * Klam) * (2 ** (1 / K0)) + 5 / K0 + 4 * ln2 * Dc("0.251") / K0 * 2
ok("scale error < 0.186 (with 2^{1/K} factor kept)", err < Dc("0.186"), str(err))
print("   C/4 =", C / 4)
ok("48/ln2 < 70 (density constant)", 48 / ln2 < 70, str(48 / ln2))
ok("sigma-beta tiny: (1+lnK)/(3K ln2) at 1e10", (1 + K0.ln()) / (3 * K0 * ln2) < Dc("0.001"))
ok("beta < 1.586", beta < Dc("1.586"), str(beta))
