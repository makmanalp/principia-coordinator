"""Independent replay of alfredrossi part 35 (n-720d67b920) constants + the 2-adic twin. Pandoro357. Stdlib only."""
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
from math import floor, ceil, log2

getcontext().prec = 60
LN2, LN3, LN10 = Dm(2).ln(), Dm(3).ln(), Dm(10).ln()
beta = LN3 / LN2
print("== ratio -> levels ==")
for R in (Dm("6.004"), Dm("6.00016")):
    Pm = 2 * R / 3
    print(f" M/m<={R}: P/m < {Pm:.6f}; K/(3m) < (P/m-1)/6 + 1/(3m) ~ {(Pm-1)/6:.5f}; 2^W < {Pm*Dm('0.51').exp():.4f} (<8)")

def part33(K):  # 12 (52 ln K / K)^0.41
    return 12 * ((52 * Dm(K).ln() / Dm(K)) ** Dm("0.41"))
print(" part-33 bound at 1e20:", f"{part33(10**20):.3e}", " at 1e100:", f"{part33(10**100):.3e}")

print("== H bounds ==")
for R, lam, K0 in ((Dm("6.004"), Dm("2e-6"), 10**20), (Dm("6.00016"), Dm("1e-35"), 10**100)):
    q = ((R / 6).ln() + lam) / LN2  # (H-1)/K < q
    print(f" M/m<={R}: (H-1)/K < {q:.6e}  => H < K/{1/q:.1f} + 1")

print("== G/K and B/K table ==")
rows = ((40, 40, Fr(1, 1000), Fr(2925, 100), 10**20), (209, 209, Fr(1, 1000), 1404, 10**100), (900, 209, Fr(1, 25000), 1404, 10**100))
for L, n, Hk, A, K in rows:
    k = floor(Fr(414, 1000) * (n - 1))
    GK = 1 - (L + 1) * (2 * Hk + Fr(1, K))
    BK = Fr(7, 9) ** k * (A + (L + 1) * (Fr(372, 1000) + Fr(3**n, K)))
    print(f" L={L} n={n} k={k}: G/K > {float(GK):.4f}  B/K < {float(BK):.4e}  G/B > {float(GK/BK):,.0f}  (G-B)/K = {float(GK-BK):.4f}")
print(" 3^40/1e20 =", float(Fr(3**40, 10**20)), " 3^209/1e100 =", float(Fr(3**209, 10**100)))
print(" A bounds: 0.351/0.012 =", 0.351 / 0.012, " 0.351/0.00025 =", 0.351 / 0.00025)
print(" free dates needed for >1.0e6 distinct binary words:", ceil(log2(1.0e6)))

print("== size of left entries vs moduli (last row) ==")
for K in (10**100, 10**200):
    mbound = Fr(K * K, 3) / Fr(25, 100000)  # m < K/(3 Lambda), K Lambda > 0.00025
    U = 4 * mbound
    print(f" K=1e{len(str(K))-1}: 4m < {float(U / K**2):.1f} K^2  = 2^{log2(U.numerator)-log2(U.denominator):.1f};"
          f"  3^900 = 2^{900*log2(3):.1f};  claimed 2700 K^2 holds? {U <= 2700 * K * K}")
    sigma_lo = float(beta)  # sigma > log2 3
    for Lw in (900,):
        sb = floor((Lw - 1) * sigma_lo)  # lower bound on sum of template steps b over Lw steps
        print(f"   sum b over {Lw} steps >= {sb}: 2^{sb} > 4m ? {2**sb > U}")
    l3 = ceil((log2(U.numerator) - log2(U.denominator)) / log2(3))
    l2 = ceil((log2(U.numerator) - log2(U.denominator) + 1) / float(beta)) + 1
    print(f"   two copies cannot share a left (b,f)-block longer than ~{min(l3, l2)} steps (3-adic {l3}, 2-adic {l2})")
