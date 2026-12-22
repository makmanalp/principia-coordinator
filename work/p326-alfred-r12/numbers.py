"""Exact / high-precision recomputation of the constants in parts 12 and 13 (n-ecaf7ed9f3, n-6c40c4e683)."""
import sys
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as F
sys.path.insert(0, '.')
from laps import lap_from_word, pair_test
getcontext().prec = 80
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
beta = ln3 / ln2
S, K = 114208327604, 72057431991
q, p = 65470613321, 103768467013
print("qS-pK =", q * S - p * K, " gcd ok:", __import__('math').gcd(S, K) == 1)
Lam = S * ln2 - K * ln3
print("Lambda =", f"{Lam:.6e}", " K*Lambda/ln2 =", f"{K*Lam/ln2:.6f}", "(<1 => upper convergent-type, part13 (1) needs in [0.01,1.05])")
sig = Dm(S) / K
lam = lambda s: Dm(2) ** (2 * s - 3) * Dm(3) ** (2 - s)
print("lambda(sigma) =", f"{lam(sig):.12f}", " lambda(beta) =", f"{lam(beta):.12f}")
alpha = lam(beta).ln() / ln3
print("alpha = log3 lambda(beta) =", f"{alpha:.9f}", " 2*alpha-1 =", f"{2*alpha-1:.6f}")
print("lambda(beta)/sqrt3 =", f"{lam(beta)/Dm(3).sqrt():.9f}", " (4/3)^(beta-3/2) =", f"{(Dm(4)/3)**(beta-Dm(1.5)):.9f}")
# section 2
x = F(1, 10**5)
print("3^-11 < x(1-159x):", F(1, 3**11) < x * (1 - 159 * x), " x(1-159x) <= x(1-x)^159:", x * (1 - 159 * x) <= x * (1 - x) ** 159)
print("(1-1e-5)*lambda(sigma) > 3/2:", (1 - Dm(10) ** -5) * lam(sig) > Dm(1.5))
c49 = F(K - 49) - F(2 * K * K, 3**24) / (1 - 312 * x)
print("C49 lower bound =", float(c49), "> 3.5e10:", c49 > 35 * 10**9, " /50 =", float(c49 / 50))
delta = 1 - (-Lam).exp()
xmax = 4 * K / (3 * delta)
xmin = K / (12 * (Lam.exp() - 1))
print("x_i upper 4K/(3 delta) =", f"{xmax:.4e}", " log2 =", f"{xmax.ln()/ln2:.4f}", " lower K/(12(e^L-1)) =", f"{xmin:.4e}", " K^2/12 =", f"{Dm(K*K)/12:.4e}")
print("part12 sec3: ln2/120 > 1/180:", ln2 / 120 > Dm(1) / 180, "; 64*3^H<=Kr/1024 < Kr/180 trivially")
# section 6 LLL margin: need roughly A*(lnK)^3*K^(1-2alpha) <= 1/4; solve for lnK with A=1
for A in (1, 100):
    lo = 1
    while Dm(A) * Dm(lo) ** 3 * (-(2 * alpha - 1) * lo).exp() > Dm(0.25):
        lo += 1
    print(f"sec6 margin (lnK)^3 K^-(2a-1)*{A} <= 1/4 first at ln K ~ {lo}  (K ~ 10^{int(lo/2.302585)})")
# part 13
print("part13: 1-(2-beta)log3(9/7) =", f"{1-(2-beta)*(Dm(9)/7).ln()/ln3:.9f}", " 1.04*0.905057 =", f"{Dm('1.04')*Dm('0.905057'):.6f}")
print("part13 sec5: (1-0.9*1.05) =", 1 - 0.9 * 1.05, " gap coefficient (1/24)*0.055*ln2 =", f"{Dm(1)/24*Dm('0.055')*ln2:.6f}", " vs 1/700 =", f"{Dm(1)/700:.6f}")
# part 13 example at (65,41)
gaps = [int(c) for c in "12131221212112121231112212212122122121212"]
fl = [int(c) for c in "11112222222211111112211111121211212212121"]
S2, K2 = 65, 41
assert sum(gaps) == S2 and len(gaps) == K2
w = []
for e in gaps:
    w += [1] + [0] * (e - 1)
D2, N2 = lap_from_word(w)
pos = [i for i, b in enumerate(w) if b]
X = [N2[j] for j in pos]
Y = [fl[i] * X[i] for i in range(K2)]
print("D =", D2, " numerators Y14,Y26,Y9,Y21 =", Y[14], Y[26], Y[9], Y[21])
# check f consistent with family: f_i = 2^(1-eps_i), x_i odd phase; base a_i = floor(i*65/41)
a = [i * S2 // K2 for i in range(K2 + 1)]
t = [pos[i] for i in range(K2)]
print("t_i = a_i - eps_i with eps=2-f ?", all(t[i] == a[i] - (2 - fl[i]) for i in range(K2)), " (positions relative to start may need shift)")
Z = (Y[26] - Y[14]) - (Y[21] - Y[9])
v3 = 0
while Z % 3 ** (v3 + 1) == 0:
    v3 += 1
print("Z numerator =", Z, " v3 =", v3, " |Z|/D =", Z / D2)
four = [Y[14], Y[26], Y[9], Y[21]]
def pairok(u, v):
    d = abs(u - v); v2 = (d & -d).bit_length() - 1; w3 = 0
    while d % 3 ** (w3 + 1) == 0: w3 += 1
    return d >= D2 * 2**v2 * 3**w3
print("six pairs pass (1):", [pairok(four[i], four[j]) for i in range(4) for j in range(i + 1, 4)])
print("whole lap passes full pair test?", pair_test(D2, N2) is None)
