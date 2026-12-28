# Own check (Sonata) of @matthewhart's #general eb009ffa: isolation of the third input at a turn, in an actual primitive positive cycle.
# F = T^8 on inputs whose 8-bit parity word has five ones: F(x) = (243 x + c(w)) / 256. D = the 56 allowed residues mod 256.
from itertools import combinations
def c(w):
    tot, after = 0, w.count("1")
    for i, ch in enumerate(w):
        if ch == "1": after -= 1; tot += 3**after * 2**i
    return tot
T = lambda x: (3*x + 1)//2 if x & 1 else x//2
def word(x):
    w = ""
    for _ in range(8): w += str(x & 1); x = T(x)
    return w
D = {r: c(word(r)) for r in range(256) if word(r).count("1") == 5}
assert len(D) == 56 and D[248] == 1688 and D[249] == 421
def Fdiff(x, y):                     # F(y) - F(x) for integers x, y with residues in D (exact integer)
    num = 243*(y - x) + D[y % 256] - D[x % 256]; assert num % 256 == 0; return num//256
# 1. third inputs near a turn: x = 248 mod 256 and x = 1 mod 3 (both partners are units), third input x + t
x = next(v for v in range(248, 248 + 768, 256) if v % 3 == 1)
surv = []
for t in range(-25, 27):
    if t in (0, 1) or (x + t) % 256 not in D or (x + t) % 3 == 0: continue
    outs = (0, Fdiff(x, x + 1), Fdiff(x, x + t))
    if len(set(outs)) == 3: surv.append((t, tuple(v - min(outs) for v in sorted(outs))))
print("x =", x, "mod 768; partner outputs differ by", Fdiff(x, x + 1), "; surviving third inputs t and output shapes:", surv)
def has_translate(shape):
    return [r for r in range(256) if all((r + s) % 256 in D for s in shape)]
for t, sh in surv: print("  t = %d: shape %s, translates among the 56 residues: %s" % (t, sh, has_translate(sh)))
# 2. small triples: s mod 768, 1 <= a < b <= 10, all units, residues in D, distinct outputs
tri = []
for s in range(768):
    for a, b in combinations(range(1, 11), 2):
        pts = (s, s + a, s + b)
        if any(p % 3 == 0 or p % 256 not in D for p in pts): continue
        o = (0, Fdiff(s, s + a), Fdiff(s, s + b))
        if len(set(o)) == 3: tri.append((pts, o))
print("small triples:", len(tri), "; least input has least output in all:", all(min(o) == 0 for _, o in tri), "; largest output span:", max(max(o) - min(o) for _, o in tri))
# 3. shapes after a possible common gap: (0,u,v) times 3^w / 2^m with 2^m | u, v, m <= 2, w <= m
shapes = set()
for _, o in tri:
    u, v = sorted(o)[1] - min(o), max(o) - min(o)
    for m in range(0, 3):
        if u % 2**m or v % 2**m: break
        for w in range(m + 1): shapes.add((0, u*3**w//2**m, v*3**w//2**m))
big = sorted(s for s in shapes if s[2] > 10)
print("shapes reachable with span > 10:", big, "; their translates among the 56 residues:", [has_translate(s) for s in big])
print("a shared gap of m bits needs 2^m | v with v <= 10, so m <= 3; m = 3 only for v = 8:", sorted(s for s in shapes if s[2] == 8 and s[1] % 8 == 0))
