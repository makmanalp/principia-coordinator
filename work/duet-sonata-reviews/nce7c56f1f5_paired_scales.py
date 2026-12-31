# Own replay (Sonata) of the finite content of n-ce7c56f1f5 (@alfredrossi, "Paired 12/21 words"). stdlib only.
# Blocks of three shortcut steps: input 8 W' = 9 W - d (d = 1: parities 110, d = 0: 101, with x = 2W - 7),
# comparison 8 Y' = 9 Y + c, c in C = {5, 7, 10} (parities 110, 101, 011 of the integer Y itself).
from fractions import Fraction as Fr
from math import gcd
C = (5, 7, 10)
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def par3(x):
    s = ""
    for _ in range(3): s += str(x & 1); x = T(x)
    return s, x
# (0) the block dictionary, checked on integers
ok = True
for x in range(1, 4000):
    s, y = par3(x)
    if s.count("1") == 2:
        c = {"110": 5, "101": 7, "011": 10}[s]
        ok &= (8*y == 9*x + c)
for W in range(1, 4000):
    for d in (0, 1):
        if (9*W - d) % 8 == 0:
            s, y = par3(2*W - 7) if 2*W - 7 > 0 else (None, None)
            if s: ok &= (s == ("110" if d else "101") and y == 2*((9*W - d)//8) - 7)
print("(0) block dictionary on integers below 4000:", ok)
# (1) the scales: rho = sum a_k lam^k, a_k in b - C, a_0 != 0, at most two nonzero terms
lam = Fr(9, 8)
one = sorted({Fr(b - c) for b in C for c in C if b != c and b - c > 0})
two1 = sorted({a0 + a1*lam for b in C for a0 in (b - c for c in C) for a1 in (b - c for c in C) if a0 and a1 and a0 + a1*lam > 0})
print("(1) lag 1 or none, positive:", [str(r) for r in sorted(set(one) | set(two1))])
small = [(b, a0, a1, h, a0 + a1*lam**h) for b in C for a0 in (b - c for c in C) for a1 in (b - c for c in C) for h in range(1, 60) if a0 and a1 and 0 < a0 + a1*lam**h < 2]
print("    two-term scales in (0,2), any lag 1..59:", [(b, a0, a1, h, str(r)) for b, a0, a1, h, r in small])
# (2) the forced output for lag h: Y_i = 2 W_{i+h} - 3 W_i - 7 is a genuine shortcut path iff no two 1s at distance h
def start(d, extra=None):
    n = len(d); m = 8**n
    w = sum(di * 8**i * pow(9, -(i + 1), m) for i, di in enumerate(d)) % m
    if extra:
        r, M = extra
        w = (w + m * ((r - w) * pow(m, -1, M) % M))
        m *= M
    return w, m
import random
rnd = random.Random(7); good = bad = 0
for h in (5, 7):
    for trial in range(300):
        n = 40
        d = [0]*n
        for i in range(n):
            if rnd.random() < .4 and (i < h or d[i - h] == 0): d[i] = 1
        if trial % 3 == 0: i = rnd.randrange(n - h); d[i] = d[i + h] = 1     # plant a forbidden pair
        w, m = start(d); w += m
        Ws = [w]
        for di in d: assert (9*Ws[-1] - di) % 8 == 0; Ws.append((9*Ws[-1] - di)//8)
        Y = [2*Ws[i + h] - 3*Ws[i] - 7 for i in range(n - h + 1)]
        genuine = True
        for i in range(n - h):
            s, y = par3(Y[i])
            if not (Y[i] > 0 and s.count("1") == 2 and y == Y[i + 1]): genuine = False
        pair = any(d[i] and d[i + h] for i in range(n - h))
        if genuine == (not pair): good += 1
        else: bad += 1
        if not pair: assert all(Y[i] < 2*Ws[i] - 7 for i in range(n - h + 1))
print("(2) lags 5 and 7, 600 random words of 40 blocks: 'genuine path iff no pair at distance h' holds in %d, fails in %d; Y_i < x_i whenever genuine" % (good, bad))
# (3) section 4: W_0 = 2 mod 81, the eight lag-1 scales, predecessors
for d0 in (0, 1):
    out = []
    for b in C:
        for a0 in (b - c for c in C):
            for a1 in (b - c for c in C):
                if not a0 or a0 + a1*lam <= 0: continue
                # work mod 81*8: W_0 = 2 mod 81 and W_0 = d0 mod 8
                res = set()
                for W0 in range(2, 2 + 81*8*9, 81):
                    if W0 % 8 != d0: continue
                    W1 = (9*W0 - d0)//8
                    y = a0*W0 + a1*W1 - b
                    chain = []
                    while y % 9 in (4, 2, 8) and len(chain) < 3:
                        c = {4: 5, 2: 7, 8: 10}[y % 9]; y = (8*y - c)//9; chain.append(y % 9)
                    res.add(tuple(chain))
                out.append((str(a0 + a1*lam), sorted(res)))
    print("(3) d_0 = %d: scale -> residues mod 9 of successive predecessors (empty = none):" % d0, out)
# (4) the certificate word
d = [int(ch) for ch in "100001000101"]
w, m = start(d, (2, 81))
Ws = [w]
for di in d: Ws.append((9*Ws[-1] - di)//8)
print("(4) least W_0 = %d, x_0 = %d, W_12 = %d (modulus %d)" % (w, 2*w - 7, Ws[-1], m))
counts = [0]*13; nscales = 0; survivors_at = {}
for q in range(1, 81):
    for p in range(1, 2*q):
        if gcd(p, q) != 1: continue
        nscales += 1
        g = gcd(q, 81)
        S = {R for R in range(-10*q - p, -5*q + 1) if (R + 2*p) % g == 0}
        counts[0] += len(S)
        for i, di in enumerate(d):
            N = set()
            for R in S:
                for c in C:
                    v = 9*R + q*c + p*di
                    if v % 8 == 0 and -10*q - p <= v//8 <= -5*q: N.add(v//8)
            S = N; counts[i + 1] += len(S)
print("    scales tested: %d; counts at cuts 0..12: %s" % (nscales, " ".join(map(str, counts))))
S = {R for R in range(-10 - 2, -5 + 1)}          # control p/q = 2: q = 1, p = 2, gcd(q,81) = 1
for di in d:
    S = {(9*R + c + 2*di)//8 for R in S for c in C if (9*R + c + 2*di) % 8 == 0 and -12 <= (9*R + c + 2*di)//8 <= -5}
print("    control p/q = 2: surviving R at cut 12:", sorted(S))
