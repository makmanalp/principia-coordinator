# Own search (Sonata) for part m-7def239add35: companion rows that are NOT descents.
# Class r mod 2^S inside res16 mod 16 on which x has no descent through clock S (3^(odd count of the first j steps) > 2^j for all 1 <= j <= S),
# and an affine companion u = (x - c)/2^a (a >= 0, -31 <= c <= 63, u < x) with T^S x = T^(S-a) u at equal odd counts (a uniform merger on the class).
import sys
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def nondesc_classes(res16, S):
    """residues r mod 2^S, r = res16 mod 16, whose parity word of length S has 3^k_j > 2^j for all j <= S"""
    out = []
    def go(r, j, x, k):          # x = T^j(r) exact for the representative r; parities of the first j steps are class-invariant mod 2^j
        pass
    # iterate by lifting: start with res16 mod 16 (4 steps determined)
    level = []
    x, k, ok = res16, 0, True
    for j in range(1, 5):
        k += x & 1; x = T(x)
        if 3**k <= 2**j: ok = False
    if ok: level = [res16]
    for j in range(5, S + 1):
        nxt = []
        for r in level:
            for rr in (r, r + (1 << (j - 1))):
                x, k = rr, 0
                for _ in range(j): k += x & 1; x = T(x)
                if 3**k > 2**j: nxt.append(rr)
        level = nxt
    return level
def merges_at(x, c, a, S):
    if (x - c) % (1 << a) or x - c <= 0: return False
    u = (x - c) >> a
    if u >= x: return False
    ks = ku = 0
    for _ in range(S): ks += x & 1; x = T(x)
    for _ in range(S - a): ku += u & 1; u = T(u)
    return x == u and ks == ku
comps = [(c, a) for a in range(0, 5) for c in range(-31, 64) if not (a == 0 and c <= 0)]
for res16 in (11, 7):
    total = 0; found = []
    for S in range(6, 19):
        cls = nondesc_classes(res16, S)
        hit = 0
        for r in cls:
            x = r + (1 << S)*100003
            for c, a in comps:
                if a < S and merges_at(x, c, a, S) and merges_at(r + (1 << S)*100004, c, a, S):
                    found.append((S, r, c, a)); hit += 1
        print("class %d mod 16, S = %2d: classes with no descent through S: %6d ; (class, companion) rows found: %d" % (res16, S, len(cls), hit), flush=True)
    print("   rows:", found[:12])
