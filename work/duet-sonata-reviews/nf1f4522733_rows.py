# Own checks (Sonata) for Anton's note n-f1f4522733. Shortcut T(2x) = x, T(2x+1) = 3x+2. A parity word W of length L with h odd
# letters has T_W(x) = (3^h x + B_W)/2^L, B_W = sum over odd positions i of 2^i 3^(odd letters after i).
import math, itertools, random
from fractions import Fraction as Fr
def B(word):
    b = 0; J = 0
    for i, ch in enumerate(word):
        if ch == "O": b = 3*b + (1 << i); J += 1
    return J, b
H = lambda digits: "".join("O"*int(d) + "E" for d in digits)
# (1) the bound B/3^h <= 5 on complete runs H_j, j >= 2, and the update z -> 1 + (2/3)^j (2z - 1)
mx = Fr(0); ok = True; rng = random.Random(1)
for _ in range(20000):
    ds = [rng.randrange(2, 9) for _ in range(rng.randrange(1, 12))]
    h, b = B(H("".join(map(str, ds)) if max(ds) < 10 else "2"))
    z = Fr(0)
    for j in reversed(ds): z = 1 + Fr(2, 3)**j * (2*z - 1)
    w = "".join("O"*j + "E" for j in ds); h, b = B(w)
    ok = ok and Fr(b, 3**h) == z and 0 <= z <= 5; mx = max(mx, z)
print("(1) 20000 random concatenations of runs with j >= 2: B/3^h equals the composed update and lies in [0, 5]: %s ; largest seen %.5f" % (ok, float(mx)))
# (2) the two cells
c1, c2 = H("2234"), H("2243")
print("(2) cells H2H2H3H4, H2H2H4H3: lengths %d, %d ; odd counts %d, %d ; constants %d, %d (note: 350951, 337127) ; 3^11 > 2^15: %s" % (len(c1), len(c2), B(c1)[0], B(c2)[0], B(c1)[1], B(c2)[1], 3**11 > 2**15))
labels = [118, 14, 138, 104, 183, 178, 196, 195, 49, 93, 19, 160, 187, 109, 47, 122]
dmin = min(bin(a ^ b).count("1") for a, b in itertools.combinations(labels, 2))
print("    sixteen labels: all distinct %s, all below 256 %s, least Hamming distance between two labels: %d (claim: at least 2)" % (len(set(labels)) == 16, max(labels) < 256, dmin))
# rank of the 16 x M matrix whose columns are (bit j of label) xor e, mapped to the two constants: all 16 column types
def rank(rows):
    M = [[Fr(v) for v in r] for r in rows]; rk = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]/M[rk][c]; M[i] = [a - f*b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
cols = []
for j in range(8):
    for e in (0, 1):
        cols.append([B(c1)[1] if ((v >> j) & 1) ^ e == 0 else B(c2)[1] for v in labels])
print("    rank of the matrix of all 16 possible columns: %d (claim: at most 9)" % rank(cols))
print("    240 - 99 log2 3 = %.4f ; 3^99 < 2^157: %s" % (240 - 99*math.log2(3), 3**99 < 2**157))
# marker OOEOOEOOO occurs only at cell starts, in every concatenation of two cells
bad = 0
for a in (c1, c2):
    for b in (c1, c2):
        s = a + b; pos = [i for i in range(len(s) - 8) if s[i:i + 9] == "OOEOOEOOO"]
        if pos != [0, 15][:len(pos)] or 0 not in pos: bad += 1
        # the second cell start (15) needs 9 letters after it: s has 30 letters, so position 15 is testable
        if 15 not in pos: bad += 1
print("    marker OOEOOEOOO in the four adjacent pairs: occurs exactly at the two cell starts in each: %s" % (bad == 0))

# (3) small exact test of (1) on least starts: rows drawn from two words U, V of the same length L and odd count h (expanding), so
#     the column of constants lies in the span of (1,...,1) and the indicator of V: d = 1 if all rows are equal, else 2.
#     slack = log2 m + d h log2 3 - k L for the least positive integer m with that word. (1) says slack >= -o(L).
def least_start(word):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0 if x0 > 0 else 1 << len(word)
rng = random.Random(3)
for L in (6, 9, 12, 15):
    worst = None; n = 0
    for _ in range(4000):
        h = rng.randrange(math.ceil(L*0.66), L)
        def rw():
            pos = set(rng.sample(range(L), h)); return "".join("O" if i in pos else "E" for i in range(L))
        U, V = rw(), rw(); k = rng.randrange(3, 9)
        pat = [rng.choice((U, V)) for _ in range(k)]
        d = 1 if len(set(pat)) == 1 else 2
        m = least_start("".join(pat)); slack = math.log2(m) + d*h*math.log2(3) - k*L; n += 1
        if worst is None or slack < worst[0]: worst = (slack, k, h, d, m)
    print("(3) L = %2d: %d random k-row words over two random words: least slack %.2f (%.2f L) at k = %d, h = %d, d = %d" % (L, n, worst[0], worst[0]/L, worst[1], worst[2], worst[3]))
