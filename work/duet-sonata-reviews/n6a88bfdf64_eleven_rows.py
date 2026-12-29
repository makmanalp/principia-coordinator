# Own exact replay (Sonata) of M. Hart's eleven-row graph, note n-6a88bfdf64. Digit j = O^(2+j) E. Shifted variable X = x + 5:
# O(X) = (3X - 4)/2, E(X) = (X + 5)/2. Links L(X) = p X/9^5, J(X) = p X/(4*9^4) - 1498/729, p = 28871.
# Each row (from, digits, to, helper): G(U(X)) = V(F(X)) with F the input map of the digits, G the helper word, U, V the links.
import random
from fractions import Fraction as Fr
P = 28871
ROWS = [("L", "0", "L", "OOE", None),
        ("L", "10000", "L", "OOOOEEEOOOOOEOEO", (15, 15, 9, 6, 7)),
        ("L", "20000", "L", "OOOEOEOOEOEOOEOOO", (15, 12, 9, 6, 11)),
        ("L", "10020000", "L", "OOOOEEEOOOOOOEEOOOEOEOOEOOO", (15, 15, 9, 6, 7)),
        ("L", "200111", "J", "OOOEOEOOEOEOOOEEOOOOOOOOO", (15, 12, 9, 6, 11)),
        ("L", "500111", "J", "OOOEEOOOEOOEOEOOOOEOOOOOOOOO", (15, 12, 9, 6, 5)),
        ("L", "1300111", "J", "OOOOEEOOEEOOOOEOOOEOEOOOOOOOOO", (15, 12, 9, 6, 10)),
        ("J", "1", "J", "EOOO", None),
        ("J", "020200111", "J", "OEOOOOOEOEOEOEOOOOOEEOOEEOOOOOOOOO", None),
        ("J", "02020000", "L", "OEOOOOOEOEOEOEOOOOOEEOEOOO", None),
        ("J", "0200010020000", "L", "OEOOOOOEOEOOOOEOOOEEEOEEOOOOEOOOOEOEOOEOOO", None)]
LINK = {"L": (Fr(P, 9**5), Fr(0)), "J": (Fr(P, 4*9**4), Fr(-1498, 729))}
def comp(f, g): return (f[0]*g[0], f[0]*g[1] + f[1])
def smap(word):                                   # shifted map of a parity word
    f = (Fr(1), Fr(0))
    for ch in word: f = comp((Fr(3, 2), Fr(-2)) if ch == "O" else (Fr(1, 2), Fr(5, 2)), f)
    return f
def parity(digits): return "".join("O"*(2 + int(d)) + "E" for d in digits)
ap = lambda f, X: f[0]*X + f[1]
okall = True
for fr, digits, to, helper, cuts in ROWS:
    lhs = comp(smap(helper), LINK[fr]); rhs = comp(LINK[to], smap(parity(digits))); okall &= lhs == rhs
    print("row %s %-14s -> %s: G(U(X)) = V(F(X)): %s ; input length %d with %d odd steps, helper length %d with %d odd steps" % (fr, digits, to, lhs == rhs, len(parity(digits)), parity(digits).count("O"), len(helper), helper.count("O")))
print("all eleven identities exact:", okall)
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def start_with(word, rng, extra):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0 + (rng.getrandbits(extra) << len(word))
def run(extra, reps, seed):
    rng = random.Random(seed); n = fail = tracked = 0; ratios = []; bycase = {}
    for _ in range(reps):
        t = rng.randrange(0, 7); state = "L"; path = [ROWS[0]]*t
        if t < 5: r0 = rng.choice(ROWS[1:7]); path.append(r0); state = r0[2]
        for _ in range(rng.randrange(2, 7)):
            r = rng.choice([r for r in ROWS if r[0] == state]); path.append(r); state = r[2]
        m = start_with("".join(parity(r[1]) for r in path) + "OO", rng, extra)      # the next run starts with OO: needed for 4 | X at the last cut
        if m < 15: continue
        n += 1; ok = True; x = m
        if t >= 5:
            for _ in range(5 * 3): x = T(x)
            y = Fr(P * (m + 5), 8**5) - 5; rest = path[5:]; st = "L"
            ok = ok and y == ap(LINK["L"], Fr(x + 5)) - 5; key = "five zeros"
        else:
            for _ in range(3 * t): x = T(x)
            row = path[t]; i = row[4][t]; key = (row[1], t)
            Y = ap(LINK["L"], Fr(9, 8)**t * (m + 5)); ok = ok and Y == ap(LINK["L"], Fr(x + 5))
            y = ap(smap(row[3][:i]), Y) - 5
            # the remaining helper letters must be legal from the integer y and end at the linked endpoint
            if y.denominator == 1 and 0 < y < m:
                h = int(y)
                for ch in row[3][i:]:
                    if (h % 2 == 1) != (ch == "O"): ok = False
                    h = T(h)
                for ch in parity(row[1]): x = T(x)
                ok = ok and Fr(h + 5) == ap(LINK[row[2]], Fr(x + 5))
            rest = path[t + 1:]; st = row[2]
        if y.denominator != 1 or not 0 < y < m: ok = False
        else:
            ratios.append(float(y/m)); bycase.setdefault(key, []).append(float(y/m))
            if t >= 5: h = int(y)
            for r in rest:
                for ch in parity(r[1]):
                    if (x % 2 == 1) != (ch == "O"): ok = False
                    x = T(x)
                for ch in r[3]:
                    if (h % 2 == 1) != (ch == "O"): ok = False
                    h = T(h)
                if Fr(h + 5) != ap(LINK[r[2]], Fr(x + 5)): ok = False
                tracked += 1
        fail += not ok
    return n, fail, tracked, ratios, bycase
for extra, seed in ((40, 1), (2, 2)):
    n, fail, tracked, ratios, bycase = run(extra, 3000, seed)
    print("free high bits %2d: %d members, failures %d ; rows tracked after entry %d ; y/m between %.4f and %.4f ; distinct entry cases met: %d of 31" % (extra, n, fail, tracked, min(ratios), max(ratios), len(bycase)))
print("slope bounds claimed: [%.5f, %.5f]" % (259839/524288, 259839/262144))
