# Finite claims of Hart's PDF for n-44c27443c7, Part I and Part III (Sonata, exact rationals).
import random, itertools
from fractions import Fraction as Fr
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def aff(word):                       # T_word as an affine map (a, b): x -> a x + b, formal
    a, b = Fr(1), Fr(0)
    for ch in word:
        if ch == "O": a, b = 3*a/2, (3*b + 1)/2
        else: a, b = a/2, b/2
    return a, b
def comp(f, g): return (f[0]*g[0], f[0]*g[1] + f[1])          # f o g
H = lambda digits: "".join("O"*int(d) + "E" for d in digits)
# (1) the 17/36 link for lengths 2, 3: F(x) + 5 = (17/36)(x + 5); H_2 -> OOE, H_3 -> EOOO
F17 = (Fr(17, 36), Fr(17*5, 36) - 5)
for U, V in (("2", "OOE"), ("3", "EOOO")):
    print("17/36 link, run %s -> %s: F o T_U = T_V o F: %s" % (U, V, comp(F17, aff(H(U))) == comp(aff(V), F17)))
# (2) the four-row table: F(x) = (43x - 352)/243
F43 = (Fr(43, 243), Fr(-352, 243))
rows = (("32", "OOOOOEE", Fr(43, 128), Fr(-141, 128)), ("42", "OOOEOOOE", Fr(129, 256), Fr(-239, 256)), ("332", "OOOOOEOEOEO", Fr(1161, 2048), Fr(-1439, 2048)), ("432", "OOOEOOOOEOEO", Fr(3483, 4096), Fr(-1717, 4096)))
for U, V, a, b in rows:
    l = comp(F43, aff(H(U))); r = comp(aff(V), F43)
    print("tile %s -> %s: F o T_U = T_V o F: %s ; equals the printed (%sx%+d)/%d: %s ; same length %s, same odd count %s" % (U, V, l == r, a.numerator, b.numerator, a.denominator, l == (a, b), len(H(U)) == len(V), H(U).count("O") == V.count("O")))
# (3) replay on integers: free concatenations of the tiles 32, 42, 332, 432 (optionally one extra 2 first)
def start_with(word, rng, extra=30):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0 + (rng.getrandbits(extra) << len(word))
rng = random.Random(8); tiles = {r[0]: r[1] for r in rows}; fail = 0; n = 0; tracked = 0; ratios = []
for trial in range(2000):
    extra2 = rng.random() < .5; seq = [rng.choice(list(tiles)) for _ in range(rng.randrange(3, 8))]
    word = ("OOE" if extra2 else "") + "".join(H(k) for k in seq)
    for ex in (30, 0):
        m = start_with(word, rng, ex)
        if m < 7: continue
        n += 1; x = m; ok = True
        if extra2:
            for _ in range(3): x = T(x)
        h = Fr(43*x - 352, 243)                      # helper F(x) at the entrance
        for idx, k in enumerate(seq):
            x2 = x
            for ch in H(k):
                if (x2 % 2 == 1) != (ch == "O"): ok = False
                x2 = T(x2)
            # helper follows V
            hv = aff(tiles[k]); h2 = hv[0]*h + hv[1]
            if h2 != Fr(43*x2 - 352, 243) or h2.denominator != 1: ok = False
            if idx == 0 and not (0 < h2 < m): ok = False
            if idx == 0: ratios.append(float(h2/m)); start_helper = int(h2)
            x, h = x2, h2; tracked += 1
        # legality of the helper's own letters from the first integral value on
        y = start_helper
        for k in seq[1:]:
            for ch in tiles[k]:
                if (y % 2 == 1) != (ch == "O"): ok = False
                y = T(y)
        fail += not ok
print("integers following free concatenations of 32, 42, 332, 432: %d members, failures %d ; tiles tracked %d ; (helper at the end of the first tile)/m between %.4f and %.4f" % (n, fail, tracked, min(ratios), max(ratios)))
# (4) Part III: input residues of the three shortest aligned blocks for r = 2 (W_i = O^i E O^2)
for w in ("EOO", "OEOO", "OOEO"):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(w):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    print("block prefix %s: input residue %d mod %d" % (w, x0, 2**len(w)))
