"""Pandoro351: exact checks of @alfredrossi part 28 (n-9fa8cf7e95) constants and section 4 illustration,
plus the short part 27 (n-06ddd9f068) checks. Own code written from the notes' statements."""
from __future__ import annotations

from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
from math import gcd

getcontext().prec = 140
LN2, LN3 = D(2).ln(), D(3).ln()
K = 205632218873398596256
S = 325919355854421968365


def Q(n: int) -> int:
    return 2 * 3**n


def residue(gaps: list[int], c: int = 1, n: int = 44) -> int:
    m = 3**n
    v = 0
    for e in gaps:
        v = (3 * v + c) * pow(2, -e, m) % m
    return v if v % 2 else v + m


def cent(v: int, q: int) -> int:
    r = v % q
    return r - q if 2 * r >= q else r


print("gcd(S,K) =", gcd(S, K))
sig = D(S) / D(K)
print("log2 3 < sigma < 2:", LN3 / LN2 < sig < 2)
lam = S * LN2 - K * LN3
print("K*Lambda =", f"{K * lam:.6f}", "in (0.018,0.02):", D("0.018") < K * lam < D("0.02"))
Z = D(K) / (3 * lam)
print("Z/K^2 =", f"{Z / D(K) ** 2:.6f}", "< 19:", Z / D(K) ** 2 < 19)
# bound (3) with H = 2: L >= 8 (Z/K^2 + (K+1)(3K+1)/(6K))
need = 8 * (Z / D(K) ** 2 + D((K + 1) * (3 * K + 1)) / D(6 * K))
L = 4 * K + 160
print("bound (3) needs L >=", f"{need - 4 * K:.4f}", "+ 4K; L - need =", f"{D(L) - need:.4f}")
print("2L < Q44:", 2 * L < Q(44), " Q44/(2L) =", f"{Q(44) / (2 * L):.5f}")
print("7L+16 < Q45:", 7 * L + 16 < Q(45), " Q45/(7L+16) =", f"{Q(45) / (7 * L + 16):.5f}")
# offset c: L_c ~ c L, threshold 7 L_c + 16 c; smallest n per c
for c in (1, 5, 7, 11, 13, 23, 1091):
    Lc = c * L
    n_mag = next(n for n in range(1, 200) if Q(n) > 7 * Lc + 16 * c)
    n_rec = next(n for n in range(1, 200) if Q(n) > 2 * Lc)
    print(f"  offset c={c}: L_c = c(4K+160), magnitude test needs n={n_mag}, recurrence n={n_rec}")

# section 4 illustration (strings read as gap lists, oldest first)
H4 = [
    "112212121221212212121221212212121221212212122",
    "212212121221212212121221212212121221212212122",
    "212212121221212212121221212212121221212212122",
]
G = [[int(ch) for ch in s] for s in H4]
print("lengths", [len(g) for g in G], "sums", [sum(g) for g in G])
r44 = [residue(g[1:], n=44) for g in G]
r45 = [residue(g, n=45) for g in G]
print("R(44) =", r44, "claimed 760020657836519755297:", all(r == 760020657836519755297 for r in r44))
print("R(45) =", r45)
print(
    "  claimed 2729562462203742221059, 4699104266570964686821 x2:",
    r45 == [2729562462203742221059, 4699104266570964686821, 4699104266570964686821],
)
dd = 2 * r45[0] - 4 * r45[1] + 2 * r45[2]
print("weight 2, centred second difference mod Q45 =", cent(dd, Q(45)), " Q44 =", Q(44), " > L:", abs(cent(dd, Q(45))) > L)

# part 27 short checks
def fwd(x: int, gaps: list[int]) -> int:
    for e in gaps:
        y = 3 * x + 1
        assert y % (1 << e) == 0 and (y >> e) % 2 == 1
        x = y >> e
    return x


print("part27 example: (2,2) from 1 ->", fwd(1, [2, 2]), "; (1,4) from 3 ->", fwd(3, [1, 4]),
      "; residues mod Q2:", residue([2, 2], n=2), residue([1, 4], n=2))
L27 = ["11221212211221212212121221212221211311213112",
       "22121212211221212212121221213121211311212221",
       "12121212211221212212121221213112121221213121"]
R = [residue([int(ch) for ch in s], n=44) for s in L27]
Rs = (R[0] - 2 * R[1] + R[2]) % Q(44)
print("part27/25 R* mod Q44 =", Rs, "claimed 1654621079333909854628:", Rs == 1654621079333909854628, f" = {Fr(Rs, K).__float__():.4f} K")
