"""Pandoro350: check of @alfredrossi part 26 (n-3ffa378746) sec. 1-4 integer certificates. Own code from the note text."""
from __future__ import annotations

from fractions import Fraction as Fr

K = 205632218873398596256
S = 325919355854421968365
j, a = 50000000000000000000, 4000000000
ENDS = [109152025159859550496, 107924457724465129536, 106696890289070708576]
LISTS = ["11221212211221212212121221212221211311213112",
         "22121212211221212212121221213121211311212221",
         "12121212211221212212121221213112121221213121"]


def bsym(i: int) -> int:  # template gap at travel index i (theta = 0)
    return ((i + 1) * S) // K - (i * S) // K


# sec 1: travel endpoints and prescribed heights
for m, (ie, w) in enumerate(zip(ENDS, LISTS)):
    assert ie * S % K == j + m * a
    hs = [1]
    for k in range(44):  # gap index ie-1-k
        i = ie - 1 - k
        e = int(w[43 - k])
        hs.append(hs[-1] + e - bsym(i))  # h_i = h_{i+1} + e_i - b_i
    hs.reverse()
    s = "".join(map(str, hs))
    print(f"stretch {m}: endpoint rank ok; heights {s}; in {{0,1}}: {set(hs) <= {0, 1}}; has 0: {0 in hs}; has 111: {'111' in s}")


def counts(l: int, s0: int, h0: int) -> list[int]:
    v = [0, 0, 0]
    v[h0] = 1
    for i in range(l):
        b = (s0 + (i + 1) * S) // K - (s0 + i * S) // K
        x, y, z = v
        v = [x + y + z, y + z, z] if b == 1 else [x + y + z, x + y + z, y + z]
    return v


def m_of(l: int) -> int:
    if l == 0:
        return 1
    best = None
    for k in range(l + 1):
        s0 = (-k * S) % K
        for h0 in range(3):
            for c in counts(l, s0, h0):
                if c and (best is None or c < best):
                    best = c
    return best


mm = [m_of(l) for l in range(82)]
print("m(80) =", mm[80], mm[80] == 27733972963436191525921443)
print("m(81) =", mm[81], mm[81] == 91078619122617226031094822)
U = min((mm[p] * mm[80 - p], p) for p in range(81))
V = min((mm[p] * mm[q], p, q) for p in range(81) for q in range(81) if 36 <= p + q <= 80)
print("U =", U, U[0] == 530737743518519500546686, " V =", V, V[0] == 1511654400)


# 45-mark (44-gap) triple-avoidance ratio, endpoints fixed, max over cuts
def avoid_ratio(l: int = 44) -> Fr:
    best = Fr(0)
    for k in range(l + 1):
        s0 = (-k * S) % K
        for h0 in range(3):
            st = {(h0, 1 if h0 > 0 else 0): 1}
            for i in range(l):
                b = (s0 + (i + 1) * S) // K - (s0 + i * S) // K
                new: dict[tuple[int, int], int] = {}
                for (h, r), c in st.items():
                    for h2 in range(3):
                        if h2 <= h + b - 1:
                            r2 = r + 1 if h2 > 0 else 0
                            if r2 >= 3:
                                continue
                            new[(h2, r2)] = new.get((h2, r2), 0) + c
                st = new
            tot = counts(l, s0, h0)
            for h2 in range(3):
                av = sum(c for (h, r), c in st.items() if h == h2)
                if tot[h2]:
                    best = max(best, Fr(av, tot[h2]))
    return best


r = avoid_ratio()
print("max avoid/total (44 gaps) =", r, r == Fr(2179077997, 103128437995497), "< 1/40000:", r < Fr(1, 40000),
      " 38*ratio < 1/1000:", 38 * r < Fr(1, 1000))
c = Fr(1000, 999) ** 4
lhs = 2 * c * (Fr(640 * K, U[0]) + Fr(67896, V[0]))
print("2c(640K/U+67896/V) =", float(lhs), "< 0.499:", lhs < Fr(499, 1000))
sw = 2 * c * (Fr(K * K, 2 * U[0]) + Fr(67896, V[0]))
print("2c(K^2/(2U)+67896/V) / (K/2000) =", float(sw / Fr(K, 2000)), "< 1:", sw < Fr(K, 2000))
print("0.999*m(80) > 2^84:", Fr(999, 1000) * mm[80] > 2**84, " 0.999*m(81) > 2^85:", Fr(999, 1000) * mm[81] > 2**85)
print("C(369,2) =", 369 * 368 // 2, " arc lengths:", [(ENDS[0] - ENDS[1]), (ENDS[1] - ENDS[2])])
