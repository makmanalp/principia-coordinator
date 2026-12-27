# Own replay (Sonata) of the cycle test in @anton's #general de6fd161 ("weighted count of forced sign changes"). stdlib, exact.
# Tile w (chronological parity bits, length l, j ones): 2^l x' = 3^j x + c(w), c(w) = sum over ones at position i of 3^(ones after i) 2^i.
# Hand check: A = 10110110 gives 81 + 108 + 72 + 96 + 64 = 421.
from itertools import combinations, product
from fractions import Fraction as F
def c(w):
    tot, after = 0, w.count("1")
    for i, ch in enumerate(w):
        if ch == "1": after -= 1; tot += 3**after * 2**i
    return tot
words = ["".join("1" if i in s else "0" for i in range(8)) for s in combinations(range(8), 5)]
A, B, D = "10110110", "00011111", "11101001"
print("words:", len(words), " c(A), c(B), c(D) =", c(A), c(B), c(D), " range of c:", min(map(c, words)), max(map(c, words)))
P, Q = 243, 256
# consistency of the affine form with the map on a few integers
T = lambda x: (3*x + 1)//2 if x & 1 else x//2
for x in range(1, 3000):
    y, w = x, ""
    for _ in range(8): w += str(y & 1); y = T(y)
    if w.count("1") == 5: assert Q*y == P*x + c(w)
# turns: larger start on tile u, smaller on tile v, difference a > 0 becomes -b < 0:  c(v) - c(u) = P a + Q b
turns = []
for u, v in product(words, repeat=2):
    d = c(v) - c(u)
    for a in range(1, d//P + 1):
        if d - P*a > 0 and (d - P*a) % Q == 0: turns.append((u, v, a, (d - P*a)//Q))
print("ordered pairs allowing a turn (u, v, a, b):", turns, " largest difference of offsets:", max(map(c, words)) - min(map(c, words)), "< 243*6 + 256 =", 243*6 + 256, "and < 243 + 256*6 =", 243 + 256*6)
turn = {(u, v): a for u, v, a, b in turns}
rows = [[A, B, D], [B, D, A], [D, D, A], [D, B, A], [B, A, B]]
h = len(rows); N = {r: set() for r in range(1, h)}
for r in range(1, h):
    for i in range(h):
        t = (i + r) % h
        for col in range(3):
            if (rows[i][col], rows[t][col]) in turn: N[r].add((col + 1, t + 1, turn[(rows[i][col], rows[t][col])]))
print("neighbourhoods:", {r: sorted(N[r]) for r in N}); allE = set().union(*N.values()); print("sizes", [len(N[r]) for r in N], "triples in all:", len(allE))
for wts in ((1, 1, 1, 1), (1, 3, 3, 1), (1, 7, 7, 1)):
    print("weights", wts, ": bound", F(sum(max(wts[r - 1] for r in N if e in N[r]) for e in allE), sum(wts)))
# broader family: empty gap before a turn needs a previous pair with 256 * 1 = 243 a' + c(u') - c(v'), i.e. c(u') - c(v') = 13 mod 243
res = sorted({(c(u) - c(v)) % 243 for u, v in product(words, repeat=2)})
print("13 among the differences of offsets mod 243:", 13 in res, " (", len(res), "residues occur )")
# all gaps zero: 13 M <= 1688
print("M <=", 1688//13, "; every start <= 129 reaches 1:", all((lambda x: [x := T(x) for _ in range(400)][-1] in (1, 2))(x) for x in range(1, 130)))
# escape comparison: the stated numeric inequalities
r = F(12913, 5000); z = F(39301, 25000)/r; t = F(160913, 100000)
lhs = (1 - z**15)/(1 - z) + z**15/(1 - z*t)
print("run series: z t =", float(z*t), "< 1 ; (1 - z^15)/(1 - z) + z^15/(1 - z t) =", float(lhs), "< r =", float(r), ":", lhs < r, "; 57569/72000 =", 57569/72000, "< 4/5")
