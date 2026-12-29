# Exhaustive check (Sonata) of the claim of Part III of Hart's PDF: at every state (a, b) (a an odd 2-adic unit, b in Z_2) of the
# affine comparison Y = a X + b, if some aligned input block gives a nonzero deficit d = k(U) - k(V), then the mean of d over the
# blocks is strictly positive. Aligned blocks for lengths r..R: W_i = O^i E O^r, 0 <= i <= R - r, with probability p_(r+i).
# The output word V on a block of length l is the first l parity letters of Y = a X + b, which depend on (a, b) mod 2^l only.
import itertools, sys
from fractions import Fraction as Fr
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def coded(word):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0
def odd_count(y, l):
    k = 0
    for _ in range(l): k += y & 1; y = T(y)
    return k
def check(r, R, weights):
    blocks = ["O"*i + "E" + "O"*r for i in range(R - r + 1)]; L = max(len(b) for b in blocks); M = 1 << L
    res = [(coded(b), len(b), b.count("O")) for b in blocks]
    # the lifts of X mod 2^len to mod 2^L do not matter: output on the block depends on Y mod 2^len
    worst = None; active = 0; inactive = 0; negmean = 0
    for a in range(1, M, 2):
        for b in range(M):
            ds = []
            for (x, l, k) in res:
                y = (a*x + b) % (1 << l); ds.append(k - odd_count(y + (1 << l)*0, l))
            if any(ds):
                active += 1; mean = sum(Fr(w)*d for w, d in zip(weights, ds)) / sum(Fr(w) for w in weights)
                if mean <= 0: negmean += 1
                if worst is None or mean < worst[0]: worst = (mean, a, b, ds)
            else: inactive += 1
    return active, inactive, negmean, worst
def maxent(r, R):
    lo, hi = 0.0, 1.0
    for _ in range(100):
        z = (lo + hi)/2
        if sum(z**(h + 1) for h in range(r, R + 1)) > 1: hi = z
        else: lo = z
    return [Fr(z**(h + 1)).limit_denominator(10**9) for h in range(r, R + 1)], z
for r, R in ((2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (2, 3)):
    for name in ("maximum entropy", "uniform"):
        if name == "uniform": w = [Fr(1)]*(R - r + 1); z = None
        else: w, z = maxent(r, R)
        act, ina, neg, worst = check(r, R, w)
        print("lengths %d..%d, %s%s: states mod 2^%d: active %d, inactive %d ; active states with mean deficit <= 0: %d ; least mean deficit %.4f at a = %d, b = %d, deficits %s" % (
            r, R, name, "" if z is None else " (z = %.4f)" % z, R + 1, act, ina, neg, float(worst[0]), worst[1], worst[2], worst[3]))
