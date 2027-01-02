# Own replay (Sonata), part m-aff7975e0eb6, items (4) and (5): @anton's n-b0097428ef (rows at multiplier 5), with the seven scanner of
# n-fdc7a7940a and the three rows at multiplier 11 of n-bd5f1abe78 for the coverage count.
from fractions import Fraction as Fr
from math import log2
import sys, os
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def aff(word, x):
    for ch in word: x = (3*x + 1)/2 if ch == "1" else x/2
    return x
# ---- (4) the six rows and the 22 transitions
ROW = {"V": lambda X: 5*X - 3, "F": lambda X: (5*X - 5)/3, "G": lambda X: 5*X - 2, "N": lambda X: 5*X - 1, "D": lambda X: 15*X - 1, "Q": lambda X: (5*X - 2)/3}
LET = {"Z": "0", "S": "10", "A": "110", "K": "1110", "SS": "1010", "AS": "11010", "KZ": "11100"}
TAB = {"V": {"S": ("V", "01"), "A": ("F", "001")},
       "F": {"Z": ("G", "1"), "A": ("F", "011")},
       "G": {"Z": ("N", "0"), "A": ("F", "100"), "SS": ("V", "1100")},
       "N": {"Z": ("D", "1"), "S": ("Q", "00"), "A": ("V", "011"), "K": ("F", "0101")},
       "D": {"A": ("V", "001"), "K": ("F", "0001")},
       "Q": {"S": ("Q", "10"), "A": ("V", "111"), "K": ("F", "1101")}}
for s in ("N", "D", "Q"):        # the compositions AS and KZ
    d1, h1 = TAB[s]["A"]; d2, h2 = TAB[d1]["S"]; TAB[s]["AS"] = (d2, h1 + h2)
    d1, h1 = TAB[s]["K"]; d2, h2 = TAB[d1]["Z"]; TAB[s]["KZ"] = (d2, h1 + h2)
n = 0; bad = []
for s, ent in TAB.items():
    for let, (d, hb) in ent.items():
        n += 1; P = LET[let]
        if len(hb) != len(P): bad.append((s, let, "length")); continue
        if any(aff(hb, ROW[s](Fr(X))) != ROW[d](aff(P, Fr(X))) for X in (9, 10, 1234567)): bad.append((s, let))
        # the count condition e a <= 3^r d A with r = 1 from V : slopes a/d are 5, 5/3, 5, 5, 15, 5/3
print("(4a) transitions checked as affine identities: %d ; failures: %s" % (n, bad))
w = "110001011100"; s = "V"; comp = ""; i = 0
while i < len(w):
    for let in ("Z", "S", "A", "K"):
        if w.startswith(LET[let], i) and let in TAB[s]: d, hb = TAB[s][let]; comp += hb; s = d; i += len(LET[let]); break
    else: break
print("(4b) V on 110001011100: ends in row %s with companion %s (note: G, 001100011011)" % (s, comp))
ok = all(ROW[k](Fr(X)) >= X for k in ROW for X in range(9, 2000))
# payment of V = 5x - 3
pay = True
for x in range(9, 300000, 2):
    V = 5*x - 3
    if x % 8 == 7: u = aff("000", Fr(V)); pay &= (u == Fr(5*x - 3, 8) and u.denominator == 1 and 21*u < 20*x and T(T(T(V))) == u)
    elif x % 64 in (27, 59): u = aff("0010", Fr(V)); pay &= (u == Fr(15*x - 5, 16) and u.denominator == 1 and 21*u < 20*x and T(T(T(T(V)))) == u)
print("(4c) all six rows >= X for 9 <= X < 2000: %s ; V = 5x - 3 is paid in at most four steps on the three classes, x < 300000: %s" % (ok, pay))
# section 4: the words Z, S, SS, AS, KZ end strictly below their start and every intermediate site; in A every later site is above the start
c4 = True
for X in range(9, 3000):
    for let in ("Z", "S", "SS", "AS", "KZ"):
        sites = [Fr(X)]
        for ch in LET[let]: sites.append(aff(ch, sites[-1]))
        c4 &= all(sites[-1] < t for t in sites[:-1])
    sites = [Fr(X)]
    for ch in "110": sites.append(aff(ch, sites[-1]))
    c4 &= all(t > X for t in sites[1:])
    z = Fr(9*X + 5, 8); v = (5*z - 5)/3
    c4 &= (v/2 == Fr(15*X - 5, 16) and 2 < v/2 < X)
print("(4d) section 4 inequalities for 9 <= X < 3000 (and v/2 = (15m - 5)/16 in (2, m)):", c4)
# ---- (5) reading lengths
def read_V(x, cap):
    s = "V"; X = x; L = 0
    while L < cap:
        b0 = X & 1
        if not b0: let = "Z"
        else:
            j = 0; Y = X
            while Y & 1 and j < 4: Y = T(Y); j += 1
            if j == 4: return L
            let = ("S", "A", "K")[j - 1]
        if let == "S" and s == "G":
            Y = T(T(X))
            if (Y & 1) and not (T(Y) & 1): let = "SS"
        if let not in TAB[s]: return L
        s = TAB[s][let][0]
        for _ in LET[let]: X = T(X)
        L += len(LET[let])
    return L
ST = {'A': (None, 'B'), 'B': ('A', 'C'), 'C': ('F', 'L'), 'D': (None, 'M'), 'E': (None, 'G'), 'F': (None, 'B'), 'G': ('F', 'H'), 'H': ('I', 'K'),
      'I': (None, 'J'), 'J': (None, 'C'), 'K': ('D', None), 'L': ('D', None), 'M': ('E', None)}
def read_seven(x, cap):          # entries of n-fdc7a7940a: state A if x = 1 mod 9; state L after 111; state L after 110111
    best = 0
    ents = []
    if x % 9 == 1: ents.append(("A", 0))
    if x % 8 == 7: ents.append(("L", 3))
    if x % 64 == 27: ents.append(("L", 6))
    for st, d in ents:
        X = x
        for _ in range(d): X = T(X)
        L = d
        while L < cap:
            st = ST[st][X & 1]
            if st is None: break
            X = T(X); L += 1
        best = max(best, L)
    return best
E11 = {"R": {"A": "M", "S": "R"}, "M": {"A": "M", "B": "H", "S": "R"}, "H": {"A": "M", "B": "H", "SS": "R"}}
def read_eleven(x, cap):         # n-bd5f1abe78: after the opening 110110 (x = 59 mod 64), row M at date six
    if x % 64 != 59: return 0
    X = x
    for _ in range(6): X = T(X)
    s = "M"; L = 6
    while L < cap:
        b = [X & 1]; Y = T(X); b.append(Y & 1); Y = T(Y); b.append(Y & 1)
        if b == [1, 1, 0]: let, ln = "A", 3
        elif b == [0, 1, 0]: let, ln = "B", 3
        elif b[:2] == [1, 0]:
            let, ln = "S", 2
            if s == "H":
                Z2 = T(T(X))
                if (Z2 & 1) and not (T(Z2) & 1): let, ln = "SS", 4
        else: return L
        if let not in E11[s]: return L
        s = E11[s][let]
        for _ in range(ln): X = T(X)
        L += ln
    return L
sys.path.insert(0, os.environ.get("ROWS_DIR", "."))
LIM = 1 << 22; cls = {"7 mod 8": [0]*6, "27 mod 64": [0]*6, "59 mod 64": [0]*6}
hist = {}
for x in range(9, LIM, 2):
    if x % 8 == 7: k = "7 mod 8"
    elif x % 64 == 27: k = "27 mod 64"
    elif x % 64 == 59: k = "59 mod 64"
    else: continue
    need = 3*log2(x); cap = int(need) + 2
    a = read_V(x, cap); b = read_seven(x, cap); c = read_eleven(x, cap)
    r = cls[k]; r[0] += 1; r[1] += (a >= need); r[2] += (b >= need); r[3] += (c >= need); r[4] += (max(a, b, c) >= need)
    m = max(a, b, c); hist[min(m, 40)//5] = hist.get(min(m, 40)//5, 0) + 1
    if k == "7 mod 8" and a > 0: r[5] += 1
tot = [sum(cls[k][i] for k in cls) for i in range(5)]
for k in cls: print("(5) class %-9s: x < 2^22: %7d ; reading >= 3 log2 x from V: %d ; seven scanner: %d ; eleven rows: %d ; any: %d" % (k, *cls[k][:5]))
print("(5) all three classes: %d ; from V: %d ; seven: %d ; eleven: %d ; any: %d (%.4f%%)" % (*tot, 100.0*tot[4]/tot[0]))
print("(5) x = 7 mod 8 with a nonempty reading from V:", cls["7 mod 8"][5])
print("(5) longest of the three readings, in steps, counts by bucket of five (last bucket is 40 or more):", [hist.get(i, 0) for i in range(9)])
# shares at other thresholds, and the largest ratio reading / log2 x
sh = {1: 0, 2: 0, 3: 0}; mx = (0, 0); tot = 0
for x in range(9, LIM, 2):
    if not (x % 8 == 7 or x % 64 in (27, 59)): continue
    lg = log2(x); cap = int(3*lg) + 2; m = max(read_V(x, cap), read_seven(x, cap), read_eleven(x, cap)); tot += 1
    for c in sh: sh[c] += (m >= c*lg)
    if x > 2**12 and m/lg > mx[0]: mx = (m/lg, x)
print("(5) longest reading >= c log2 x for c = 1, 2, 3: %s of %d ; largest ratio for x > 2^12: %.3f at x = %d" % (sh, tot, mx[0], mx[1]))
