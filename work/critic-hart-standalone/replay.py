#!/usr/bin/env python3
"""Exact-integer replay for the review of matthewhart's standalone criterion (n-e3606f461d).
Stdlib only; our own code written from the PDF's statements (nothing from its archive is run).
Usage: python3 -I replay.py"""
from fractions import Fraction as F
from itertools import product
from math import log2, sqrt
def Td(x, d=1): return x // 2 if x % 2 == 0 else (3 * x + d) // 2
def Tl(e, l, d=1):
    j = 0
    for _ in range(l):
        j += e % 2; e = Td(e, d)
    return e, j
print("== 1. four-bin price (Part I s1)")
r = F(5, 4); assert r**3 < 2 and r**2 > F(3, 2)
U = [4, 9, 6, 3]                      # U_i on (W_i, W_{i-1}, W_{i-2}, W_{i-3})
# U_{i+1} = 4W_{i+1}+9W_i+6W_{i-1}+3W_{i-2};  ineq(i-1): W_{i+1} >= W_{i-1}+W_{i-2}+W_{i-3}-W_i - err
lhs = [9 - 4, 6 + 4, 3 + 4, 4]
slack = [F(a) - F(10, 9) * b for a, b in zip(lhs, U)]
print("  U_{i+1} >= %s.W - 4err ; slack over (10/9)U_i = %s" % (lhs, [str(s) for s in slack])); assert min(slack) >= 0
print("== 2. controlled division (Part I s2)")
def division(u, v, w, z, d=1, lmin=1):
    det = w * v - u * z; l = lmin
    while pow(2, l, u) != 1 % u or det % 2**l == 0: l += 1
    E = (2**l - 1) * det // u; b0, j = Tl(E, l, d); M = 3**j * w; r0 = (3**j * z + b0) % M
    for n in range(50, 90):
        n2 = 2**l * n + (2**l - 1) * v // u
        assert u * n2 + v == 2**l * (u * n + v) and w * n2 + z == 2**l * (w * n + z) + E
        Z = w * n2 + z
        for _ in range(l): Z = Td(Z, d)
        assert Z == 3**j * (w * n + z) + b0 and Z % M == r0 and (Z - b0) % 3**j == 0
    return l, E, j, b0, M, r0
print("  (n, 5n-1) with l=2:", division(1, 0, 5, -1, lmin=2), " paper: l=2 E=3 j=2 b0=8 M=45")
x, y, k = 30279, 30280, 15
fx = [(30279 + 294912 * n, 30280 + 294912 * n) for n in range(3)]
red = []
for a, b in fx:
    for _ in range(k): a, b = Td(a), Td(b)
    red.append((a, b))
print("  30279+294912n, +1 after 15 steps:", red[0], "slopes", red[1][0] - red[0][0], red[1][1] - red[0][1])
for d in (-5, 7, -7, -13, 5, 11, -11, 13):
    l, E, j, b0, M, r0 = division(1, 0, 1, abs(d), d)
    print("  world %+d pair (n, n+%d): l=%d E=%d j=%d b0=%d M=%d ; b0 mod d = %d" % (d, abs(d), l, E, j, b0, M, b0 % abs(d)))
print("== 3. residue access (s2) and its failure when p | gcd(d, M)")
def access(M, r0, d=1):
    cur = {r0}; inv2 = pow(2, -1, M)          # cur = residues that reach r0 in exactly L moves
    for L in range(1, 400):
        cur = {x for x in range(M) if (x * inv2) % M in cur or ((3 * x + d) * inv2) % M in cur}
        if len(cur) == M: return L
    return None
print("  M=45 r0=44 world 1: common L0 =", access(45, 44), "; M=15 r0=1 world 5:", access(15, 1, 5), "; M=21 r0=1 world 7:", access(21, 1, 7))
print("== 4. one-step offset formula and bounds (s3), all states to depth 12 from (h,b')=(0,1)")
def step(h, b, a, c, d=1):
    h2 = h + c - a
    if h2 >= 0: return h2, F(3**c * b + d * c - d * 3**h2 * a, 2)
    return 1, F(d - 3 * b, 2)             # reversal h=0,a=1,c=0
seen = {(0, 1)}; fr = [(0, 1)]; nst = 0
for depth in range(12):
    nf = []
    for h, b in fr:
        for a, c in product((0, 1), repeat=2):
            if (c - a - b) % 2: continue            # parities of the two arms differ by b' mod 2
            h2, b2 = step(h, b, a, c); assert b2.denominator == 1; b2 = int(b2); nst += 1
            # check against integers
            Y = 2 * 3**8 + a + 2 * 7
            lo, hi = Y, 3**h * Y + b
            assert lo % 2 == a and hi % 2 == c
            lo2, hi2 = Td(lo), Td(hi)
            if h + c - a >= 0: assert hi2 == 3**h2 * lo2 + b2
            else: assert lo2 == 3 * hi2 + b2
            U0, U1 = F(abs(b), 3**h), F(abs(b2), 3**h2)
            assert U1 <= F(3**a, 2) * U0 + 1
            if (h2, b2) not in seen: seen.add((h2, b2)); nf.append((h2, b2))
    fr = nf
print("  %d transitions, %d states: formula and U' <= 3^a' U/2 + 1 hold; theta=%.6f" % (nst, len(seen), (1 + sqrt(3)) / (2 * sqrt(2))))
print("== 5. merger prescription (s3 bullets) in world d")
def prescribe(h, b, d=1, cap=400):
    """follow the paper's bullets; return number of prescribed bits to merger, or None"""
    n = 0
    while n < cap:
        if h == 0 and b == 0: return n
        if h > 0:
            if b == 0: a, c = 1, 1
            elif b % 2 == 0: a, c = 0, 0
            else: a, c = 1, 0
            h, b = step(h, b, a, c, d); b = int(b)
        else:
            b = abs(b)
            if b % 2 == 0: b //= 2                      # both even
            else: h, b = 1, (3 * b + d) // 2             # smaller even, larger odd
        n += 1
    return None
mx = 0
for h in range(0, 7):
    for b in range(-3000, 3001):
        if h == 0 and b == 0: continue
        n = prescribe(h, b); assert n is not None; mx = max(mx, n)
print("  world 1: all (h<=6, |b'|<=3000) merge, at most %d prescribed bits; (0,1) merges in %d" % (mx, prescribe(0, 1)))
for d in (-1, 5, -5, 7, -7, 11, -11, 13, -13):
    # exhaustive: every parity choice, ordinary moves only, depth 22 from (0,1)
    fr = {(0, 1)}; merged = False; inv = True
    for depth in range(22):
        nf = set()
        for h, b in fr:
            for a, c in product((0, 1), repeat=2):
                if (c - a - b) % 2: continue
                h2, b2 = step(h, b, a, c, d); b2 = int(b2)
                if h2 == 0 and b2 == 0: merged = True
                if abs(d) > 1 and b2 % abs(d) == 0: inv = False
                if abs(b2) < 10**6: nf.add((h2, b2))
        fr = nf
    print("  world %+d: paper's prescription from (0,1): %s ; any merger by ordinary moves within 22 steps: %s%s" % (
        d, prescribe(0, 1, d), merged, "" if abs(d) == 1 else " ; offset stays nonzero mod d: %s" % inv))
print("== 6. Part II s1: swap, subset sums, decoding, L_1 1, small-l b(l,u)")
assert (F(1, 2) + F(3, 8)) - (F(1, 4) + F(3, 8)) == F(1, 4)
for D in (5, 7, 11, 13, 25, 35):
    for trial in range(40):
        units = [u for u in range(1, D) if __import__("math").gcd(u, D) == 1]
        cs = [units[(trial * 7 + i * i + 3 * i) % len(units)] for i in range(D - 1)]
        S = {0}
        for c in cs: S = S | {(s + c) % D for s in S}
        assert len(S) == D
print("  swap difference 1/4 exact; D-1 unit choices cover Z/D for D in 5,7,11,13,25,35 (40 unit lists each)")
def words(l, smax):
    def rec(pref, s):
        if len(pref) == l: yield tuple(pref); return
        for g in range(1, smax - s - (l - len(pref) - 1) + 1):
            yield from rec(pref + [g], s + g)
    yield from rec([], 0)
def Nw(w):                                  # N = 2^s B_w
    s = sum(w); S = 0; N = 0
    for i, g in enumerate(w): S += g; N += 3**i * 2**(s - S)
    return N
for l, smax in ((6, 18), (8, 20)):
    seenN = {}
    for w in words(l, smax):
        key = (sum(w), Nw(w)); assert key not in seenN; seenN[key] = w
    print("  decoding: l=%d, all %d words with total <= %d give distinct (s, N)" % (l, len(seenN), smax))
print("  L_1 1 on y mod 3:", [str(3 * sum(F(1, 2**g) for g in range(1, 60) if (pow(2, g, 3) * yy) % 3 == 1)) for yy in range(3)], "(up to 2^-60 tail)")
def btable(l, smax, umax):
    """b(l,u) for D=1, letters conditioned on total <= smax (mass reported)"""
    P = {}; mass = F(0)
    for w in words(l, smax):
        s = sum(w); p = F(1, 2**s); mass += p
        B = (Nw(w) * pow(2, -s, 3**umax)) % 3**umax
        P[(s, B)] = P.get((s, B), 0) + p
    out = []
    for u in range(1, umax + 1):
        Q = {}; Qp = {}
        for (s, B), p in P.items():
            Q[(s, B % 3**u)] = Q.get((s, B % 3**u), 0) + p
            Qp[(s, B % 3**(u - 1))] = Qp.get((s, B % 3**(u - 1)), 0) + p
        tot = F(0)
        for (s, zl), pp in Qp.items():
            for t in range(3): tot += abs(Q.get((s, zl + t * 3**(u - 1)), 0) - pp / 3)
        out.append(float(tot / mass))
    return float(mass), out
for l, smax in ((6, 22), (9, 26)):
    m, bt = btable(l, smax, (6 * l) // 5 + 1)
    print("  b(%d,u), u=1..%d (D=1, mass %.4f kept):" % (l, len(bt), m), " ".join("%.3f" % v for v in bt), " sum b^2=%.3f  l^(4/5)=%.2f" % (sum(v * v for v in bt), l**0.8))
rho = log2(3)
print("  constants: sqrt3/(2sqrt2-1)=%.4f  .94(1.9-rho)=%.4f>.06rho=%.4f  .90(1.9-rho)=%.4f>.10rho=%.4f  3^6=%d<2^10  (9/8)/16=%.4f<0.1" % (
    sqrt(3) / (2 * sqrt(2) - 1), .94 * (1.9 - rho), .06 * rho, .9 * (1.9 - rho), .1 * rho, 3**6, 9 / 8 / 16))
print("  5x+1: (1+sqrt5)/(2sqrt2)=%.4f (>1)  mean gap 2 < log2 5=%.4f  5^6=%d > 2^10" % ((1 + sqrt(5)) / (2 * sqrt(2)), log2(5), 5**6))
print("== 7. labels: statement (2), flux identity, s5 relations")
LIM = 1 << 20
def table(target=None, d=1):
    """g[x]=1 iff orbit of x under T_d visits target (target=None: reaches 1), x < LIM"""
    g = bytearray(LIM); tgt = 1 if target is None else target
    for x in range(1, LIM):
        y = x; n = 0; val = 0
        while True:
            if y == tgt: val = 1; break
            if y < x: val = g[y]; break
            y = Td(y, d); n += 1
            if y == x or n > 3000: val = 0; break
        g[x] = val
    return g
def disc(g, q):
    cnt = [0] * q
    for x in range(1, LIM):
        if g[x]: cnt[x % q] += 1
    tot = sum(cnt); return max(abs(q * c - tot) for c in cnt) / LIM
labs = {"visits5": table(5), "avoids341(=visits 341)": table(341), "3x+5 reaches 1": table(None, 5), "3x-1 reaches 1": table(None, -1)}
for name, g in labs.items():
    print("  %-24s rho=%.4f  max_class |q*count_r - total|/X at X=2^20:" % (name, sum(g) / LIM), " ".join("q=%d: %.5f" % (q, disc(g, q)) for q in (3, 5, 7, 9, 15)))
g = labs["visits5"]
Y, Z = 20000, 26000
lhs = 2 * sum(F(g[m], m) for m in range(Y + 1, Z + 1)) - sum(F(g[m], m) for m in range(Y // 2 + 1, Z // 2 + 1))
rhs = sum(F(6 * g[y], 2 * y - 1) for y in range(3 * Y // 2 + 1, 3 * Z // 2 + 1) if y % 3 == 2)
print("  flux reindexing (visits5, Y=20000, Z=26000): 2S(Y,Z]-S(Y/2,Z/2] == sum_{y=2 mod 3} 6g(y)/(2y-1):", lhs == rhs)
H = [0] * LIM; Dc = [0] * LIM
for x in range(1, LIM):
    H[x] = H[x - 1] + g[x]; Dc[x] = Dc[x - 1] + (1 if x > 1 and g[x] != g[x - 1] else 0)
w2 = max((abs(H[2 * N] - 2 * H[N]) - Dc[2 * N]) for N in range(10, LIM // 2 - 1))
w3 = max((abs(H[3 * N] - 3 * H[N]) - 2 * Dc[3 * N] - 3 * Dc[2 * N]) for N in range(10, LIM // 3 - 1))
print("  s5 (visits5): max(|H(2N)-2H(N)| - D(2N)) = %d ; max(|H(3N)-3H(N)| - 2D(3N) - 3D(2N)) = %d" % (w2, w3))
for name in ("3x+5 reaches 1",):
    g5 = labs[name]
    print("  3x+5: (5n+5 -> g=1, 7n+15 -> g=0) count on [2^15,2^16):", sum(1 for n in range(1 << 15, 1 << 16) if g5[5 * n + 5] and not g5[7 * n + 15]),
          " reversed:", sum(1 for n in range(1 << 15, 1 << 16) if not g5[5 * n + 5] and g5[7 * n + 15]))
