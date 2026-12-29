# Own exact replay (Sonata) of Anton's note n-184966ca73 ("Four shorts now suffice"). Shortcut T(2x) = x, T(2x+1) = 3x+2.
# H_h = O^h E. Words that freely concatenate the tiles  S = H_2,  L1 = H_3 H_2^4,  L2 = H_4 H_2^4.
# Helper: X = x + 5 at a tile boundary; when 9^5 | X put Y = y + 5 = p X / 9^5, p = 28871. Over the next tile the helper is claimed
# to follow OOE (for S), OOOOEEEOOOOOEOEO (for L1), OOOEOEOOEOEOOEOOO (for L2), and to satisfy Y' = p X'/9^5 again.
# Entrance: with at least five shorts first, the smaller start is C(m+5) - 5 after those five, C = p/8^5. Otherwise t shorts
# (0 <= t <= 4) then a long tile j give Y = C((3/2)^j((9/8)^t(m+5) - 4) + 4), and from Y - 5 the inverse words of the table
# (O(z) = (2z-1)/3, E(z) = 2z, applied in the order printed) give an integer strictly between 0 and m.
import random
from fractions import Fraction as Fr
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
P = 28871; N9 = 9**5
TILE = {"S": "OOE", "L1": "OOOE" + "OOE"*4, "L2": "OOOOE" + "OOE"*4}
HELP = {"S": "OOE", "L1": "OOOOEEEOOOOOEOEO", "L2": "OOOEOEOOEOEOOEOOO"}
TABLE = {(0, 1): "O", (1, 1): "O", (0, 2): "OO", (1, 2): "OO", (2, 1): "OEOEOOO", (3, 1): "OEOEOOO", (2, 2): "OOO", (3, 2): "OOO", (4, 1): "OEOEOOOO", (4, 2): "OOO"}
for k in TILE: assert len(TILE[k]) == len(HELP[k]) and TILE[k].count("O") == HELP[k].count("O")
def start_with(word, rng, extra=40):
    m0 = 0
    for t, ch in enumerate(word):
        x = m0
        for _ in range(t): x = T(x)
        if (x % 2 == 1) != (ch == "O"): m0 += 1 << t
    return m0 + (rng.getrandbits(extra) << len(word))
def follows(x, word):
    for ch in word:
        if (x % 2 == 1) != (ch == "O"): return None
        x = T(x)
    return x
rng = random.Random(21); stats = {"members": 0, "entrance_fail": 0, "track_fail": 0, "tiles_tracked": 0, "five_short": 0}; ratios = []; rows = {}
for trial in range(3000):
    t = rng.randrange(0, 7)                          # number of initial shorts (5, 6 = the five-short case)
    j = rng.choice((1, 2))
    tail = [rng.choice(("S", "L1", "L2")) for _ in range(rng.randrange(3, 9))]
    seq = ["S"]*t + (["L1" if j == 1 else "L2"] if t < 5 else []) + tail
    word = "".join(TILE[k] for k in seq)
    m = start_with(word, rng)
    if m < 27: continue
    stats["members"] += 1
    # entrance
    x = m; ok = True
    if t >= 5:
        for _ in range(5): x = follows(x, TILE["S"])
        Y = Fr(P, 8**5) * (m + 5); used = 5; stats["five_short"] += 1
        if Y.denominator != 1 or Y != Fr(P * (x + 5), N9): ok = False
        z = Y - 5; inv = ""
    else:
        for k in seq[:t + 1]: x = follows(x, TILE[k])
        used = t + 1
        Y = Fr(P, 8**5) * (Fr(3, 2)**j * (Fr(9, 8)**t * (m + 5) - 4) + 4)
        if Y.denominator != 1 or Y != Fr(P * (x + 5), N9): ok = False
        z = Y - 5; inv = TABLE[(t, j)]
        for ch in inv:
            z = (2*z - 1)/3 if ch == "O" else 2*z
    if ok and (z.denominator != 1 or not 0 < z < m): ok = False
    if ok:
        z0 = int(z); w = z0
        for _ in range(len(inv)): w = T(w)
        if w != Y - 5: ok = False                    # the forward orbit of the smaller start reaches the helper
    if not ok: stats["entrance_fail"] += 1; continue
    ratios.append(float(z / m)); rows.setdefault((min(t, 5), j if t < 5 else 0), []).append(float(z/m))
    # tracking over the remaining tiles
    y = int(Y) - 5
    for k in seq[used:]:
        if (x + 5) % N9 != 0 or y + 5 != P * (x + 5)//N9: stats["track_fail"] += 1; break
        x2 = follows(x, TILE[k]); y2 = follows(y, HELP[k])
        if x2 is None or y2 is None or (x2 + 5) % N9 != 0 or y2 + 5 != P * (x2 + 5)//N9: stats["track_fail"] += 1; break
        x, y = x2, y2; stats["tiles_tracked"] += 1
print(stats)
print("smaller start / m: between %.4f and %.4f over all members" % (min(ratios), max(ratios)))
for key in sorted(rows): print("   t = %s, j = %d: %4d members, ratio %.4f to %.4f" % (("%d" % key[0]) if key[0] < 5 else ">=5", key[1], len(rows[key]), min(rows[key]), max(rows[key])))
print("C = p/8^5 = %.5f ; starts 1..26 all reach 1: %s" % (P/8**5, all(any(True for _ in [0]) and (lambda v: (lambda f: f(f, v))(lambda f, u: True if u == 1 else f(f, T(u))))(s) for s in range(1, 27))))
