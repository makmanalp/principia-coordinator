# Own computation (Sonata) for part m-7def239add35: explicit companion rows on full 2-adic classes that contain candidates.
import sys
sys.setrecursionlimit(100000)
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def N(x): return (3*x - 1)//2 if x & 1 else x//2
def run(x, s, f=T):
    k = 0; w = ""
    for _ in range(s): k += x & 1; w += str(x & 1); x = f(x)
    return x, k, w
def short_descent(r, K=12):
    x, s = r, 1
    for j in range(K + 1):
        if 0 < x < r and s <= (1 << j): return True
        if x & 1: s *= 3
        x = T(x)
    return False
extra = [(6,5,1,15,7),(4,10,81,1275,1007),(5,11,81,2247,1775),(0,9,729,433,303),(0,9,729,604,423),(6,12,81,303,239),(1,10,729,273,191),(4,13,729,6891,4839),(4,13,729,8907,6255),(4,13,729,10251,7199),(0,11,2187,325,303),(0,11,2187,919,859),(0,11,2187,991,927),(0,11,2187,1000,935),(0,11,2187,1090,1019),(0,11,2187,1171,1095),(0,11,2187,2170,2031),(1,12,2187,111,103),(1,12,2187,1213,1135),(1,12,2187,1623,1519)]
mods = [((1 << a) * f, res) for a, _, f, res, _ in extra]
nodesc = [not short_descent(r) for r in range(4096)]
def cand(n):
    return (n % 16 in (7, 11, 15) and nodesc[n % 4096] and n % 9 in (0, 1, 3, 6, 7) and n % 81 != 10 and n % 729 != 592
            and n % 2187 not in (205, 273) and not any(n % m == res for m, res in mods))
# Anton's language (for "is it already marked?")
ROWS = {"A": [((1, 2), "A", 0), ((1, 2, 2), "A", 0), ((1, 3), "D", 0), ((1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2), "B", 0)],
        "B": [((1,), "C", 1), ((1, 1, 2), "C", 0), ((1, 1, 1, 2, 2), "B", 0), ((1, 1, 2, 2), "B", 0), ((1, 4), "A", 0), ((1, 1, 4, 2), "A", 0)],
        "C": [((1, 2), "C", 0), ((1, 2, 2), "B", 0), ((1, 1, 2, 2), "B", 0), ((1, 4, 2), "A", 0), ((1, 1, 4, 2), "A", 0), ((1, 4, 3), "D", 0)],
        "D": [((1,), "D", 0)]}
def apply(x, gaps):
    for e in gaps:
        if x % 2 == 0: return None
        n = 3*x + 1
        if n % (1 << e): return None
        x = n >> e
    return x
memo = {}
def reach(S, x):
    k = (S, x)
    if k in memo: return memo[k]
    memo[k] = False; r = False
    if S == "D" and x % 8 == 5: r = True
    else:
        for gaps, Dst, needodd in ROWS[S]:
            y = apply(x, gaps)
            if y is None or (needodd and y % 2 == 0): continue
            if reach(Dst, y): r = True; break
    memo[k] = r
    return r
def lang_marked(n): return reach("A", n) or reach("D", n) or (n % 4 == 3 and (reach("B", n) or reach("C", n)))
def row(r, S, c, a, f=T, sgn=1):
    """check the row on the class r mod 2^S at 3000 points; return (holds, A, k, word of x, word of u)"""
    ok = True
    x0 = r + (1 << S)*5
    y0, k0, wx = run(x0, S, f); u0 = (x0 - sgn*c) >> a; z0, k1, wu = run(u0, S - a, f)
    for t in range(3000):
        x = r + (1 << S)*t
        if x - sgn*c <= 0: continue
        if (x - sgn*c) % (1 << a): ok = False; break
        y, k, _ = run(x, S, f); z, kk, _ = run((x - sgn*c) >> a, S - a, f)
        ok &= (y == z and k == kk == k0)
    A = run(r, S, f)[0] if r - sgn*c > 0 else None
    return ok, A, k0, wx, wu
for (res16, r, S, comps) in ((11, 29435, 15, ((5, 1), (4, 0), (5, 0))), (11, 21659, 15, ((9, 1), (8, 0))), (7, 15591, 15, ((15, 3), (11, 1), (10, 0)))):
    print("class %d mod 2^%d (inside %d mod 16; r mod 4096 = %d):" % (r, S, res16, r % 4096))
    for c, a in comps:
        ok, A, k, wx, wu = row(r, S, c, a)
        print("   companion (x - %d)/%d: T^%d x = T^%d u on the class: %s ; odd count %d ; T^%d(r + 2^%d t) = %s + 3^%d t ; x word %s ; u word %s" % (c, 1 << a, S, S - a, ok, k, S, S, A, k, wx, wu))
    cs = [n for n in range(r, 1 << 22, 1 << S) if cand(n)]
    print("   candidates in the class below 2^22: %d (least %s) ; marked by the four-set language: %d" % (len(cs), cs[:4], sum(lang_marked(n) for n in cs)))
    # control: mirrored class and companion in the 3x-1 world
    rm = (-r) % (1 << S)
    for c, a in comps[:1]:
        ok, A, k, wx, wu = row(rm, S, c, a, f=N, sgn=-1)
        print("   control 3x-1: class %d mod 2^%d, companion (x + %d)/%d: N^%d x = N^%d u: %s ; cycle minima 5, 17 in the class: %s" % (rm, S, c, 1 << a, S, S - a, ok, [m for m in (5, 17) if m % (1 << S) == rm]))
# the (x-1)/2 family on candidates: smallest clock
def first_merge(x, c, a, Smax):
    u = (x - c) >> a; xs, ks, us, ku = x, 0, u, 0
    for _ in range(a): ks += xs & 1; xs = T(xs)
    for S in range(a + 1, Smax + 1):
        ks += xs & 1; xs = T(xs); ku += us & 1; us = T(us)
        if xs == us and ks == ku: return S
    return None
best = {}
for n in range(27, 1 << 22, 16):
    if cand(n):
        S = first_merge(n, 1, 1, 40)
        if S: best.setdefault(S, set()).add(n % (1 << S))
Smin = min(best)
print("companion (x-1)/2 on candidates = 11 mod 16 below 2^22: smallest clock S = %d, classes mod 2^%d that occur: %s ; distribution of S: %s" % (Smin, Smin, sorted(best[Smin])[:4], {S: len(v) for S, v in sorted(best.items())[:8]}))
