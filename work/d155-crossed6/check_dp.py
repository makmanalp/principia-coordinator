"""Cross-check the trailing-block count W[g] used in bound81.py: for every word length j <= 16
and even-count e, count words with C81 directly from r_w and compare with
sum_g W[g] * C(j-4-g, e-g). Control: a mutated target (16 -> 17) must change the counts."""
from itertools import combinations
from math import comb


def W_table(G: int, target: int) -> list[int]:
    inv2 = pow(2, -1, 81)
    W = [0] * (G + 1)
    cur = {(0, 0): 1}
    for pos in range(G + 4):
        nxt: dict = {}
        for (k, s), c in cur.items():
            g = pos - k
            if g < G:
                nxt[(k, s)] = nxt.get((k, s), 0) + c
            s2 = (s + 3**k * pow(inv2, pos, 81)) % 81
            if k == 3:
                if s2 == target and g <= G:
                    W[g] += c
            else:
                nxt[(k + 1, s2)] = nxt.get((k + 1, s2), 0) + c
        cur = nxt
    return W


def direct(j: int, e: int, shift: int) -> int:
    m = j - e
    n = 0
    for pos in combinations(range(j), m):
        rw = sum(3 ** (m - 1 - k) * 2**p for k, p in enumerate(pos))
        if (rw - (8 + shift) * 2**j) % 81 == 0:  # shift=0: C81
            n += 1
    return n


W = W_table(20, 16)
ok = True
for j in range(4, 17):
    for e in range(0, j - 3):
        f = sum(W[g] * comb(j - 4 - g, e - g) for g in range(0, e + 1))
        d = direct(j, e, 0)
        ok &= f == d
print("DP == direct for j<=16:", ok)
# control: mutate the residue target; formula with target 16 must then disagree somewhere
d_mut = [direct(j, e, 1) for j in range(8, 13) for e in range(0, j - 3)]
f16 = [sum(W[g] * comb(j - 4 - g, e - g) for g in range(e + 1)) for j in range(8, 13) for e in range(0, j - 3)]
print("control (8->9 in C81) disagrees with target-16 DP:", d_mut != f16)
