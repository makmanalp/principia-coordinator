"""Count inverse paths from a positive integer z (prime to 3) with moves z->2z and z->(2z-1)/3 (integral, unit mod 3),
m moves, exactly ceil(m/2) odd moves, |J_j - j/2| <= C throughout, last move odd, offset U <= 1/2.
Compare log2(count)/m with gamma = 1 - log2(3)/2 (L15041 at p = 1/2). Also check the forward identity
x = 2^m 3^-n (z - U) and the even count floor(m/2) on every path found."""
import math, sys
from fractions import Fraction as Fr
G = 1 - math.log2(3) / 2
def count(z, m, C):
    n_need = (m + 1) // 2
    # state: (current value w, odd moves so far J, offset U, last move odd?)
    layer = {(z, 0, Fr(0), False): 1}
    for j in range(1, m + 1):
        nxt = {}
        for (w, J, U, last), c in layer.items():
            # even move w -> 2w
            if abs(J - j / 2) <= C:
                key = (2 * w, J, U, False); nxt[key] = nxt.get(key, 0) + c
            # odd move w -> (2w-1)/3, must be integral and a unit mod 3
            if (2 * w - 1) % 3 == 0:
                w2 = (2 * w - 1) // 3
                if w2 % 3 != 0 and w2 > 0 and abs(J + 1 - j / 2) <= C:
                    U2 = U + Fr(3 ** J, 2 ** j)   # 3^{i-1} 2^{-S_i} with i = J+1, S_i = j
                    key = (w2, J + 1, U2, True); nxt[key] = nxt.get(key, 0) + c
        layer = nxt
    tot = 0; bad = 0
    for (w, J, U, last), c in layer.items():
        if J == n_need and last and U <= Fr(1, 2):
            tot += c
            if Fr(w) != Fr(2 ** m, 3 ** J) * (z - U): bad += 1
    return tot, bad
for z in (5, 7, 11, 13, 17, 101, 1001):
    row = []
    for m in (20, 30, 40, 50):
        t, bad = count(z, m, 3)
        row.append(f"m={m}: {t} ({math.log2(t)/m:.3f})" + (" BAD" if bad else ""))
    print(f"z={z}: " + "; ".join(row))
print(f"gamma = {G:.4f}")
