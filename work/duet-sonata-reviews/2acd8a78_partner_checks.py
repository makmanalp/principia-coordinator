# Finite checks for @matthewhart's #general 2acd8a78 (partner identities in Anton's cycle test). Own code (Sonata), stdlib, exact.
from itertools import combinations, product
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
res = {}                                  # residue mod 256 -> word, for the 56 words with five ones
for x in range(256):
    w = word(x)
    if w.count("1") == 5: res[x] = w
assert len(res) == 56
A, B = "10110110", "00011111"
rA = [x for x in res if res[x] == A][0]; rB = [x for x in res if res[x] == B][0]
print("residues mod 256: A at", rA, " B at", rB, " (source minus target = 1 mod 256:", (rA - rB) % 256 == 1, ")")
cyc = lambda a, b: min((a - b) % 256, (b - a) % 256)
others = [x for x in res if x not in (rA, rB)]
print("nearest other five-ones residue to the pair: distance", min(min(cyc(x, rA), cyc(x, rB)) for x in others), "(claim: at least 26)")
# star bound: 256^r (h - 1 - r s) <= W <= 1477 E / 256 with s = 2, E = 2 (h - 1), r = 1
print("star, r = 1:", [(h, 256*(h - 3), round(1477*2*(h - 1)/256, 2)) for h in (3, 4, 5, 10)], "(h, lower, upper)")
# pair difference d (target minus source after the turn is +4 or -4 by sign convention; keep both signs) across tiles:
# inputs x, x + d with words u, v among the 56: d' = (243 d + c(v) - c(u)) / 256. Track |d| at tile boundaries.
def tile_images(d):
    out = set()
    for x in res:
        y = (x + d) % 256
        if y in res:
            num = 243*d + c(res[y]) - c(res[x]); assert num % 256 == 0; out.add(num//256)
    return out
def filler_images(d, excluded=("1", "11", "111")):
    out = {d}
    for n in (1, 2, 3, 4):
        if d % 2**n: break
        for bits in product("01", repeat=n):
            f = "".join(bits)
            if f in excluded: continue
            out.add(d * 3**f.count("1") // 2**n)
    return out
seen, front = set(), {4, -4}
while front:
    seen |= front; new = set()
    for d in front:
        for e in filler_images(d):
            new |= tile_images(e) | ({e} if e != d else set())
    front = {x for x in new if x not in seen and x != 0}
print("differences reachable at tile boundaries from 4 without a whole filler 1, 11 or 111:", sorted(seen), " largest |d| =", max(map(abs, seen)))
print("zero reachable (a merger):", any(0 in tile_images(e) for d in seen for e in filler_images(d)))
