"""Exact recomputation of the constants in n-3eb3195778 sections 2-5 (Pandoro324).
Written from the statement; Decimal at 80 digits for ln2, ln3 (only to bracket Lambda)."""
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as F
from math import gcd, comb, ceil, floor, log, exp

getcontext().prec = 80
S, K = 114208327604, 72057431991
q, p, L = 65470613321, 103768467013, 24
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
Lam = S * ln2 - K * ln3
sigma = F(S, K)
print("gcd", gcd(S, K), "qS-pK", q * S - p * K, "3/2<sigma<2", F(3, 2) < sigma < 2)
print("Lambda", Lam)
# (1) bounds
eL = Lam.exp()
up1 = 4 * Dm(K) / (3 * (1 - 1 / eL))
lo1 = Dm(9) * K / 10 / (12 * (eL - 1))
print("x upper (i in J)", up1, " x lower", lo1, " > 2^68:", lo1 > 2**68)
# (2) RHS with r=1
rhs2 = 4 * Dm(K) * (1 + Lam) / (3 * Lam) * (ln2 / K + Lam)
print("rhs(2)", rhs2, " < 265e9:", rhs2 < Dm(265 * 10**9))
# tighter, without the (1+Lam) slack: x_max * (ln2/K + Lam)
print("up1*(ln2/K+Lam)", up1 * (ln2 / K + Lam))
mn = min(((i + L) * S) // K - (i * S) // K for i in range(0, 200000))
print("floor(24 sigma)", (L * S) // K, "min a_{i+24}-a_i over first 2e5 i:", mn)
U = (L * S) // K - 1
print("2^(U+1)", 2 ** (U + 1), " margin 2^(U+1)/rhs2 =", Dm(2 ** (U + 1)) / rhs2)
# section 3 counts
runs = 1 + ceil(24 * (sigma - 1))
print("runs touched <=", runs, "(24(sigma-1)=", float(24 * (sigma - 1)), ")")
best = max(2**a * 3**b for b in range(0, 17) for a in range(0, 17) if a + b <= 16 and a + 2 * b <= 27)
print("max 2^a3^b", best, "== 2^5 3^11:", best == 2**5 * 3**11)
starts = ceil(F(4 * K, 5) - 75)
sel = ceil(F(starts, 159))
print("starts >=", starts, "selected >=", sel, "(claimed 362553116)")
expo = F(362553116, best)
print("exponent", float(expo), " e^-exponent", exp(-float(expo)), " < 1e-27:", exp(-float(expo)) < 1e-27)
# exceptional index: m with a_{m+q}-a_m != p ; count residues m mod K with (m*S) % K == K-1
m0 = (-pow(S, -1, K)) % K
print("exceptional m0", m0, "check", ((m0 + q) * S) // K - (m0 * S) // K - p)
print("min(q,K-q)", min(q, K - q))
# wrap boundary gap
print("a_K - a_{K-1} =", S - ((K - 1) * S) // K)
# section 4
c49 = F(9 * K, 10) - 49 - F(2 * K * K, 3**24)
print("C49 lower", float(c49), " > 2.8e10:", c49 > 28 * 10**9, " /50 =", float(c49 / 50))
# 48 marks: min over a+2b>=48 of 2^a 3^b
print("min vectors 48 marks", min(2**a * 3**b for b in range(0, 25) for a in range(0, 49) if a + 2 * b >= 48) == 3**24)
