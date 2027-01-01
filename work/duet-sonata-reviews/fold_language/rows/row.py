# Own computation (Sonata) for part m-7def239add35: companion rows for candidates 7 and 11 mod 16.
# A row here: an affine companion u(x) = (x - c)/2^a < x and clocks (S, S - a) with T^S x = T^(S-a) u(x) and equal odd counts,
# valid on a full class x = r mod 2^S (an affine identity on the class: equal values at one point plus equal slopes).
import sys
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def N(x): return (3*x - 1)//2 if x & 1 else x//2
def run(x, s, f=T):
    k = 0
    for _ in range(s): k += x & 1; x = f(x)
    return x, k
# (1) the row of crest_complement_43 at crest length m = 2: x = 587 mod 1024, companion e = (x - 1)/2, clocks (10, 9)
ok = True; first = None
for t in range(0, 200000):
    x = 587 + 1024*t
    a, ka = run(x, 10); b, kb = run((x - 1)//2, 9)
    ok &= (a == b and ka == kb)
print("(1) x = 587 mod 1024 (inside 11 mod 16): T^10 x = T^9((x-1)/2) with equal odd counts for t < 200000:", ok, "; odd count", run(587, 10)[1], "; e.g. x = 587: T^10 =", run(587, 10)[0], ", companion 293: T^9 =", run(293, 9)[0])
# (2) all stop classes for the companion e = (x-1)/2 inside 11 mod 16 and for e, (x-7)/8 inside 7 mod 16, first merge at total clock S <= 24
def first_merge(x, c, a, Smax):
    u = (x - c) >> a
    xs, ks, us, ku = x, 0, u, 0
    for _ in range(a): ks += xs & 1; xs = T(xs)
    for S in range(a + 1, Smax + 1):
        ks += xs & 1; xs = T(xs); ku += us & 1; us = T(us)
        if xs == us and ks == ku: return S
    return None
def classes(res16, c, a, Smax):
    out = {}
    for S in range(5, Smax + 1):
        cnt = 0
        for r in range(res16, 1 << S, 16):
            if (r - c) % (1 << a): continue
            if first_merge(r + (1 << S)*7, c, a, S) == S and first_merge(r + (1 << S)*12, c, a, S) == S: cnt += 1
        if cnt: out[S] = cnt
    return out
for res16, c, a in ((11, 1, 1), (7, 1, 1), (7, 7, 3)):
    cl = classes(res16, c, a, 20)
    dens = sum(v / (1 << (S - 4)) for S, v in cl.items())
    print("(2) class %d mod 16, companion (x - %d)/%d: first-merge stop classes mod 2^S by S: %s ; 2-adic share of the class marked by S <= 20: %.4f" % (res16, c, 1 << a, cl, dens))
# (3) candidates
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
for res16, comps in ((11, ((1, 1),)), (7, ((1, 1), (7, 3)))):
    tot = hit = in587 = 0; by = {}
    for n in range(res16, 1 << 22, 16):
        if n <= 23 or not cand(n): continue
        tot += 1
        best = None
        for c, a in comps:
            S = first_merge(n, c, a, 40)
            if S is not None and (best is None or S < best[0]): best = (S, c, a)
        if best: hit += 1; by[best[1:]] = by.get(best[1:], 0) + 1
        if res16 == 11 and n % 1024 == 587: in587 += 1
    print("(3) candidates = %d mod 16 below 2^22: %d ; with a uniform merger by total clock 40 through these companions: %d (%.2f%%) ; by companion (c, a): %s%s" % (
        res16, tot, hit, 100*hit/tot, by, " ; candidates in the class 587 mod 1024: %d" % in587 if res16 == 11 else ""))
# (4) control 3x-1: mirrored row x = -587 = 437 mod 1024, companion (x + 1)/2, clocks (10, 9)
okc = True
for t in range(0, 50000):
    x = 437 + 1024*t
    a, ka = run(x, 10, N); b, kb = run((x + 1)//2, 9, N)
    okc &= (a == b and ka == kb)
print("(4) control 3x-1: x = 437 mod 1024: N^10 x = N^9((x+1)/2):", okc, "; cycle minima in the class: 5 mod 1024 = 5, 17 mod 1024 = 17 (neither is 437); 5 mod 16 =", 5 % 16, ", 437 mod 16 =", 437 % 16)
mc = {}
for m in (5, 17):
    for c, a in ((-1, 1),):
        u = (m + 1)//2; xs, us, ks, ku, S0 = m, u, 0, 0, None
        ks += xs & 1; xs = N(xs)
        for S in range(2, 200):
            ks += xs & 1; xs = N(xs); ku += us & 1; us = N(us)
            if xs == us and ks == ku: S0 = S; break
        mc[m] = S0
print("    control: does a cycle minimum ever merge with its companion (m+1)/2 at equal odd counts within 200 clocks?", mc)
