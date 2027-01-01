# Own search (Sonata) for part m-7def239add35, exhaustive in the constant c.
# For every class r mod 2^S inside res16 mod 16 with no descent through clock S (3^(k_j) > 2^j for all 1 <= j <= S), with T^S(r + 2^S t) = A + 3^k t:
# every affine companion u = (x - c)/2^a with a uniform merger T^S x = T^(S-a) u at equal odd counts corresponds to an integer u0 with
# T^(S-a) u0 = A along a word with exactly k odd steps (then u = u0 + 2^(S-a) t, c = r - 2^a u0).  So the backward tree of A lists them all.
import sys
sys.setrecursionlimit(10000)
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def nondesc_classes(res16, S):
    x, k, ok = res16, 0, True
    for j in range(1, 5):
        k += x & 1; x = T(x)
        if 3**k <= 2**j: ok = False
    level = [res16] if ok else []
    for j in range(5, S + 1):
        nxt = []
        for r in level:
            for rr in (r, r + (1 << (j - 1))):
                x, k = rr, 0
                for _ in range(j): k += x & 1; x = T(x)
                if 3**k > 2**j: nxt.append(rr)
        level = nxt
    return level
def back(v, L, k, out):
    """all integers u with T^L u = v using exactly k odd steps (u may be any integer)"""
    if L == 0:
        if k == 0: out.append(v)
        return
    if k > L: return
    if L > k: back(2*v, L - 1, k, out)                 # the step was even: u = 2v
    if k > 0 and (2*v - 1) % 3 == 0:
        w = (2*v - 1)//3
        if w % 2: back(w, L - 1, k - 1, out)           # the step was odd: u = (2v - 1)/3, u odd
AMAX = 8
for res16 in (15, 11, 7):
    tot_rows = 0; ex = []; dens = 0.0; hist = {}
    for S in range(5, (17 if res16 == 15 else 26)):
        cls = nondesc_classes(res16, S)
        rows = 0; marked = 0
        for r in cls:
            x, k = r, 0
            for _ in range(S): k += x & 1; x = T(x)
            A = x; got = False
            for a in range(0, AMAX + 1):
                out = []
                back(A, S - a, k, out)
                for u0 in out:
                    c = r - (u0 << a)
                    if a == 0 and c <= 0: continue          # need u < x; for a >= 1 this holds for all large x in the class
                    rows += 1; got = True
                    hist[(c, a)] = hist.get((c, a), 0) + 1
                    if len(ex) < 6 and res16 != 15: ex.append((S, r, c, a))
            marked += got
        tot_rows += rows; dens += marked / (1 << (S - 4))
        print("class %2d mod 16, S = %2d: classes with no descent through S: %6d ; with at least one companion row at clock S: %5d ; rows: %5d" % (res16, S, len(cls), marked, rows), flush=True)
    print("   total rows %d ; companions (c, a): count, most frequent first: %s ; examples (S, r, c, a): %s" % (tot_rows, sorted(hist.items(), key=lambda kv: -kv[1])[:10], ex[:4]), flush=True)
