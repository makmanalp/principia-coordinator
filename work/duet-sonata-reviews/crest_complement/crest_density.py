# Own replay (Sonata): (a) the 3393 table entries of CrestComplementMergers.lean as a set (the Lean file is read as data only);
# (b) candidate-weighted densities.  MixedShortcutCandidate is re-implemented here from its Lean definition.
import re, sys
def T(x): return (3*x + 1)//2 if x & 1 else x//2
# (a) my first-merge classes at clocks <= 20, d in {1,3,5}, complementary half (Y = 0 mod 4)
mine = set()
U = 20
for d in (1, 3, 5):
    p3 = 3**d
    for Y0 in range(0, 1 << U, 4):
        X, y, ox, oy = p3*(Y0 + 1) - 1, Y0, 0, 0
        for u in range(1, U + 1):
            if X & 1: ox += 1
            if y & 1: oy += 1
            X, y = T(X), T(y)
            if X == y and ox + d == oy:
                mine.add((d, u, Y0 % (1 << u))); break
lean = open(sys.argv[1]).read()
body = lean[lean.index("def table0"):lean.index("def allPairCerts")]
theirs = {tuple(map(int, m)) for m in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", body)}
print("(a) my first-merge classes: %d ; table entries: %d ; identical sets: %s" % (len(mine), len(theirs), mine == theirs))
# (b) candidate set, from the Lean definitions
def slope_and_iter(r, j):
    s = 1
    for _ in range(j):
        if r & 1: s *= 3
        r = T(r)
    return r, s
def short_descent(r, K=12):
    x, s = r, 1
    for j in range(K + 1):
        if 0 < x < r and s <= (1 << j): return True
        if x & 1: s *= 3
        x = T(x)
    return False
extra = [(6,5,1,15,7),(4,10,81,1275,1007),(5,11,81,2247,1775),(0,9,729,433,303),(0,9,729,604,423),(6,12,81,303,239),(1,10,729,273,191),(4,13,729,6891,4839),(4,13,729,8907,6255),(4,13,729,10251,7199),(0,11,2187,325,303),(0,11,2187,919,859),(0,11,2187,991,927),(0,11,2187,1000,935),(0,11,2187,1090,1019),(0,11,2187,1171,1095),(0,11,2187,2170,2031),(1,12,2187,111,103),(1,12,2187,1213,1135),(1,12,2187,1623,1519)]
mods = [((1 << a) * f, res) for a, _, f, res, _ in extra]
M = 4096 * 2187
nodesc = [not short_descent(r) for r in range(4096)]
w = [0]*4096; total = 0
for n in range(M):
    if n % 16 not in (7, 11, 15): continue
    if not nodesc[n % 4096]: continue
    if n % 9 not in (0, 1, 3, 6, 7): continue
    if n % 81 == 10 or n % 729 == 592 or n % 2187 in (205, 273): continue
    if any(n % m == res for m, res in mods): continue
    w[n % 4096] += 1; total += 1
print("(b) candidate classes mod 2^12 3^7: %d of %d = %.8f (85/3072 = %.8f)" % (total, M, total/M, 85/3072))
mask = open("mask20.bin", "rb").read()
half = sum(1 for K in range(3, 1 << 20, 4) if mask[K]) / (1 << 18)
MOD = 1 << 20
crest = table = 0.0          # densities (fractions of all integers) of candidates covered by crest_merge / by the table
for r in range(4096):
    if not w[r]: continue
    wr = w[r] / 2187 / 4096
    if r == 4095:            # m >= 12: K uniform over odd residues, all d <= 5 allowed
        crest += wr * 0.5; table += wr * 0.5 * half; continue
    m = ((r + 1) & -(r + 1)).bit_length() - 1
    k0 = (r + 1) >> m; step = 1 << (12 - m); cnt = 1 << (8 + m); c1 = c2 = 0
    p = pow(3, m, MOD)
    for t in range(cnt):
        K = (p * (k0 + step*t)) % MOD
        if K & 3 == 1: c1 += 1
        else:
            mk = mask[K]
            if (mk & 1 and m >= 1) or (mk & 2 and m >= 3) or (mk & 4 and m >= 5): c2 += 1
    crest += wr * c1 / cnt; table += wr * c2 / cnt
cand = total / M
print("    crest_merge share of candidate density: %.4f%% ; table share: %.4f%% ; together: %.4f%%" % (100*crest/cand, 100*table/cand, 100*(crest + table)/cand))
print("    coverage of the complementary half at clock 20 (d in 1,3,5): %.6f ; of a whole class m >= 5: %.4f%%" % (half, 100*(0.5 + 0.5*half)))
bym = {}
for r in range(4096):
    if w[r] and r != 4095:
        m = ((r + 1) & -(r + 1)).bit_length() - 1; bym[m] = bym.get(m, 0) + w[r]
print("    candidate weight by m = v2(n+1) (share of candidate density):", {m: round(v/total, 4) for m, v in sorted(bym.items())}, "m>=12:", round(w[4095]/total, 5))
