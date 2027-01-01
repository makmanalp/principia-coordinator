# Own search (Sonata) for part m-7def239add35: affine companions u = (x - c)/2^a (a >= 0, u < x, u > 0) with a uniform merger
# T^S x = T^(S-a) u at equal odd counts on a full class x = r mod 2^S inside 11 mod 16 or 7 mod 16,
# keeping only classes that contain MixedShortcutCandidates (2-adic part of the candidate test: r mod 16 and no short descent mod 4096).
import sys
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def short_descent(r, K=12):
    x, s = r, 1
    for j in range(K + 1):
        if 0 < x < r and s <= (1 << j): return True
        if x & 1: s *= 3
        x = T(x)
    return False
nodesc = [not short_descent(r) for r in range(4096)]
def compatible(r, S):
    """does the class r mod 2^S contain a residue mod 4096 without short descent?"""
    if S >= 12: return nodesc[r % 4096]
    return any(nodesc[(r + (k << S)) % 4096] for k in range(1 << (12 - S)))
def merges_at(x, c, a, S):
    if (x - c) % (1 << a) or x - c <= 0: return False
    u = (x - c) >> a
    ks = ku = 0
    for _ in range(S): ks += x & 1; x = T(x)
    for _ in range(S - a): ku += u & 1; u = T(u)
    return x == u and ks == ku
SMAX = 15
for res16 in (11, 7):
    found = {}
    for a in range(0, 5):
        for c in range(-31, 32):
            if a == 0 and c <= 0: continue
            prev = set()                                   # classes already merged at a smaller S (as residues mod 2^S')
            for S in range(max(a + 1, 5), SMAX + 1):
                mod = 1 << S
                for r in range(res16, mod, 16):
                    if any((r % (1 << s2)) == r2 for s2, r2 in prev): continue
                    big = r + mod*1001
                    if merges_at(big, c, a, S) and merges_at(r + mod*1002, c, a, S):
                        prev.add((S, r))
                        if compatible(r, S): found.setdefault((c, a), []).append((S, r))
    print("class %d mod 16: companions (x - c)/2^a with a uniform merger on a class that contains candidates, S <= %d:" % (res16, SMAX))
    for (c, a), lst in sorted(found.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        lst.sort()
        print("   c = %3d, a = %d: %3d classes ; smallest: %s" % (c, a, len(lst), ", ".join("%d mod 2^%d" % (r, S) for S, r in lst[:3])))
    if not found: print("   none")
