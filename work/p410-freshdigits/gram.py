"""Exact Gram entries G[k][l] = int_1^2 tau(m_k(s)) tau(m_l(s)) ds, m_k(s) = 1 + 2 floor(4^k s / 2),
tau(m) = 3*1_{3|m} - 1. Checks anton's bound |G[k][l]| <= 4 * 4^-|k-l| off the diagonal."""
from fractions import Fraction


def tau(m: int) -> int:
    return 2 if m % 3 == 0 else -1


def gram(k: int, l: int) -> Fraction:
    hi = max(k, l)
    cells = 4**hi  # s in [1,2) split into cells of length 4^-hi; m_j constant on each
    tot = 0
    for i in range(cells):
        s_num = cells + i  # s = s_num / 4^hi
        mk = 1 + 2 * ((s_num * 4**k // 4**hi) // 2)
        ml = 1 + 2 * ((s_num * 4**l // 4**hi) // 2)
        tot += tau(mk) * tau(ml)
    return Fraction(tot, cells)


worst = 0.0
for k in range(1, 8):
    for l in range(1, k + 1):
        g = gram(k, l)
        if k != l:
            worst = max(worst, abs(float(g)) * 4 ** (k - l))
        elif k <= 3:
            print("diag", k, g, float(g))
print("max |G_kl| * 4^|k-l| off-diagonal, k,l<=7:", round(worst, 4))
