"""Independent check of n-7280023662 (alfredrossi, part 7). Stdlib, exact integers.
Written from the statements; lists X, Y rebuilt from the strings in n-60ca565ef3 sec 3."""
from fractions import Fraction as F
import math

XS = "2124422412223263344212232444432321212113141221132121111613421131"
YS = "4322524122321242444412442324722311111121351213111111122732241123"

def positions(first, s, D=155):
    p = [0, first]
    for ch in s:
        p.append(p[-1] + int(ch))
    p.append(D)
    return p  # 67 positions, w_0..w_65 then D

def numer(w):
    R = 0
    for wj in w[:-1]:  # h = 66 terms
        R = 3 * R + 2 ** wj
    return R

X = positions(2, XS); Y = positions(1, YS)
assert len(X) == 67 and X[-1] == 155 and Y[-1] == 155, (X[-2], Y[-2])
assert all(b > a for a, b in zip(X, X[1:])) and all(b > a for a, b in zip(Y, Y[1:]))
M = [(a + b) // 2 for a, b in zip(X, Y)]
RX, RM, RY = numer(X), numer(M), numer(Y)
print("R_X", RX, RX == 9559207019367763903204822207478896886535929431)
print("R_M", RM, RM == 20537394344323961503023987204641668904513352949)
print("R_Y", RY, RY == 69545854511858296205072107511887516902159252325)
span = F(RY - RX, 2 ** 155)
print("span/2^155 =", float(span), "in (1.3134,1.3135):", F(13134, 10000) < span < F(13135, 10000))
thr = 2 * (1 + F(3 ** 66, 2 ** 155))
print("threshold 2(1+3^66/2^155) =", float(thr), " span < thr:", span < thr, " 3^66/2^155 =", float(F(3**66, 2**155)))
print("Y-X range", min(b - a for a, b in zip(X, Y)), max(b - a for a, b in zip(X, Y)))
# general segment identity: F_w(z) = (3^h z + R_w)/2^D reproduces the step-by-step map
def run(z, w):
    for a, b in zip(w, w[1:]):
        e = b - a
        num = 3 * z + 1
        z = F(num, 2 ** e)
    return z
z0 = F(12345)
assert run(z0, X) == (3 ** 66 * z0 + RX) / F(2 ** 155)
print("affine segment identity OK (rational input)")

# closure identity (2) on random rational cycles with common stretch, exact
import random
random.seed(1)
def cycle_z(words, d=1):
    """words: list of gap lists (full copy words, common+differing). Return rational 3x+d cycle inputs."""
    full = [e for w in words for e in w]
    K = len(full); P = sum(full)
    starts = []
    pos = 0
    for w in words:
        starts.append(pos); pos += len(w)
    zs = []
    for st in starts:
        rot = full[st:] + full[:st]
        N = 0; t = 0
        for e in rot:
            N = 3 * N + 2 ** t; t += e
        zs.append(F(d * N, 2 ** P - 3 ** K))
    return zs
def Rw(gaps):
    R = 0; t = 0
    for e in gaps:
        R = 3 * R + 2 ** t; t += e
    return R
bad = 0
for trial in range(300):
    n = random.randint(2, 5); u = random.randint(0, 3); h = random.randint(1, 4)
    common = [random.randint(1, 3) for _ in range(u)]
    D = h + random.randint(0, 5)
    ws = []
    for i in range(n):
        cuts = sorted(random.sample(range(1, D), h - 1)) if h > 1 else []
        g = [b - a for a, b in zip([0] + cuts, cuts + [D])]
        ws.append(g)
    U = sum(common); g_ = u + h; E = U + D
    if 2 ** (n * E) == 3 ** (n * g_):
        continue
    d = random.choice([1, 5, -1, 7, 11])
    zs = cycle_z([common + w for w in ws], d)
    for i in range(n):
        for j in range(n):
            dij = (zs[i] - zs[j]) / 2 ** (U + 1)
            d1 = (zs[(i + 1) % n] - zs[(j + 1) % n]) / 2 ** (U + 1)
            lhs = d * (Rw(ws[i]) - Rw(ws[j]))
            if lhs != 2 * (2 ** E * d1 - 3 ** g_ * dij):
                bad += 1
print("closure identity d*(R_i-R_j) = 2(2^E d_{i+1,j+1} - 3^g d_ij): failures", bad, "in 300 random rational cycles (worlds 1,5,-1,7,11)")

# Sec 4 table
for n, g, E, Rr in [(5, 190537, 301994, 156), (5, 72057431991, 114208327604, 59200696)]:
    Rchk = (E - g) // (178 * (n - 1))
    N = (n - 1) * Rr; h = 66 * N; D = 155 * N; U = E - D
    lhs_bits = h * math.log2(1.5)  # log2((3/2)^h) > log2((3/2)^h - 1)
    rhs_bits = U + 1  # log2(2^{U+1}(1+3^g/2^E)) > U+1
    print(f"n={n} g={g} E={E}: R={Rchk} (claimed {Rr}) h={h} D={D} U={U} coprime={math.gcd(g,E)==1} "
          f"glog23<E<2g={g*math.log2(3)<E<2*g}; log2 LHS of (4) < {lhs_bits:.1f} vs RHS > {rhs_bits}: (4) fails={lhs_bits < rhs_bits}")
