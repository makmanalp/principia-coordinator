# Own numerics (Sonata) for F. Franz's n-56c91e1a9f: the price of early exits in the ordinary graph through H.
# Odd starts 1 <= x < 2L, L = floor((floor(H/2) + 1)/3). Follow the shortcut T; an exit happens at an odd input u with 3u + 1 > H.
# j = number of odd inputs up to and including the exiting one; i = shortcut date of the exit (the step that would leave the box).
# Filter A: j <= b = floor(log_3(H/2)). Filter B: i <= floor(log2 x).
# m(u) = floor(2 log2 u), y = (3x+1)/2, w(x) = 3 (x/y)^2 m(y) - (4/3)(m(x) + 2/3).
# Hand case H = 100: L = 17, x = 33: 3*33 + 1 = 100 is not above H, so 33 -> 50 -> 25 -> 38 -> 19 -> 29 -> 44 -> 22 -> 11 -> 17 -> 26 -> 13 -> 20 ...
#   never exits; x = 27: 27 -> 41, and 3*41 + 1 = 124 > 100: exit at the second odd input, j = 2, i = 2.
import math, sys
import numpy as np
def exits(H):
    L = (H//2 + 1)//3
    x = np.arange(1, 2*L, 2, dtype=np.int64); cur = x.copy()
    J = np.zeros(len(x), dtype=np.int64); date = np.zeros(len(x), dtype=np.int64)
    ej = np.zeros(len(x), dtype=np.int64); ei = np.zeros(len(x), dtype=np.int64)
    idx = np.nonzero(cur > 1)[0]
    while len(idx):
        c = cur[idx]; odd = c & 1 == 1
        out = odd & (3*c + 1 > H)
        o = idx[out]; ej[o] = J[o] + 1; ei[o] = date[o] + 1
        keep = ~out; idx = idx[keep]; c = c[keep]; odd = odd[keep]
        J[idx] += odd; date[idx] += 1
        cur[idx] = np.where(odd, (3*c + 1) >> 1, c >> 1)
        idx = idx[cur[idx] > 1]
    return x, ej, ei
x, ej, ei = exits(100)
assert ej[(27 - 1)//2] == 2 and ei[(27 - 1)//2] == 2 and ej[(33 - 1)//2] == 0
def mfun(arr): 
    v = np.floor(2*np.log2(arr.astype(np.float64)) + 1e-12)
    return v
gam = (4/3)*(2*math.log2(1.5) - 2/3); v = .75*math.log2(3) - 1
print("gamma = %.6f, v = %.6f ; limit quoted for H S2 / m(H): 0.04606774529 -> lambda = %.6f" % (gam, v, 0.04606774529*math.log2(3)/gam))
print("H, b, filter A: H S1, H S2, S1/(2b), S2/(2 gamma b) | filter B: H S1, H S2 | all exits: H S1")
prev = None
for e in range(12, int(sys.argv[1]) + 1):
    for H in (2**e, 3*2**(e - 1)):
        x, ej, ei = exits(H); b = math.floor(math.log(H/2)/math.log(3) + 1e-12)
        xf = x.astype(np.float64); y = (3*xf + 1)/2
        w = 3*(xf/y)**2*mfun((3*x + 1)//2 if False else y) - (4/3)*(mfun(x) + 2/3)
        A = (ej > 0) & (ej <= b); B = (ei > 0) & (ei <= np.floor(np.log2(xf) + 1e-12)); allx = ej > 0
        S = lambda mask, wt: float(H*np.sum(wt[mask]/xf[mask]**2))
        one = np.ones(len(x))
        print("%9d %2d | %.5f %.5f  %.5f %.5f | %.5f %.5f | %.5f" % (H, b, S(A, one), S(A, w), S(A, one)/(2*b), S(A, w)/(2*gam*b), S(B, one), S(B, w), S(allx, one)), flush=True)
