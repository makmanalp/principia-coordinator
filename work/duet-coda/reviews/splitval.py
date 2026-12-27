"""Coda: check for alfredrossi 53285633 (stdlib). Lifts Y with F_j=2^{v2(Y_j)} in {1,2,4}, 2^{b_j}Y_{j+1}=3Y_j+F_j, fixed clocks.
(a) two lifts first separating at j: v2(Y-Y') = C_{0,j} + min(v2 F_j, v2 F'_j);
(b) homogeneity: if y1,y2 first separate at j' > j and y1,y3 first separate at j, then v2(y1-y2) > v2(y1-y3)
    (so each child is one class mod 2^{v_j+1} and odd multiples of 2^{-v_j-1} cancel between equal child populations)."""
import random
from itertools import product
random.seed(5)
def traj(Y, b):
    w = []
    for bj in b:
        F = Y & -Y
        if F > 4: return None
        n = 3 * Y + F
        if n % (1 << bj): return None
        w.append(F); Y = n >> bj
    return tuple(w)
v2 = lambda x: (x & -x).bit_length() - 1
fa = fb = na = nb = 0
for d in range(2, 9):
    for b in product((1, 2), repeat=d):
        C = [0]
        for x in b: C.append(C[-1] + x)
        lifts = [(Y, w) for Y in range(1, 2 ** (sum(b) + 4)) if (w := traj(Y, b))]
        if len(lifts) < 3: continue
        for _ in range(3000):
            (y1, w1), (y2, w2) = random.sample(lifts, 2)
            if w1 == w2: continue
            j = next(i for i in range(d) if w1[i] != w2[i]); na += 1
            if v2(y1 - y2) != C[j] + min(v2(w1[j]), v2(w2[j])): fa += 1
        for _ in range(3000):
            (y1, w1), (y2, w2), (y3, w3) = random.sample(lifts, 3)
            if len({w1, w2, w3}) < 3: continue
            j12 = next(i for i in range(d) if w1[i] != w2[i]); j13 = next(i for i in range(d) if w1[i] != w3[i])
            if j12 > j13:
                nb += 1
                if not v2(y1 - y2) > v2(y1 - y3): fb += 1
print(f"(a) pairs {na}, valuation-formula failures {fa}; (b) triples {nb}, homogeneity failures {fb}")
