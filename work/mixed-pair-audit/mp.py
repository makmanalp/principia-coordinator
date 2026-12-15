#!/usr/bin/env python3
"""Exact replay for the audit of n-d666ffd2cd (mixed-pair obstruction). Stdlib only, exact rationals.
Mixed pair (x2,x3): x2 in Z_(2), x3 in Z_(3); shortcut T_d chooses the branch on both by parity of x2.
Sections: A replay U->M; B tests at U (band, random, sharp threshold); C component bounds;
D stop times / natural intercepts; F positive pair U'; G scaled witness in worlds d."""
import sys, random
from fractions import Fraction as Fr
random.seed(1)

def odd2(x):            # parity of a 2-integral rational
    assert x.denominator % 2 == 1
    return x.numerator % 2 == 1
def step(P, d=1):
    x2, x3 = P
    if odd2(x2): return ((3*x2+d)/2, (3*x3+d)/2), 1
    return (x2/2, x3/2), 0
def v(p, n):
    n = abs(n); c = 0
    while n % p == 0: n //= p; c += 1
    return c
def U(R, d=1):  return (Fr(-(2**R+1)*d, 3), Fr((2**R-1)*d, 3))
def Up(R):      return (Fr(2**R-1, 3), Fr(2**(R+2)-1, 3))
def is_pow(q, base):    # q == base^n for an integer n (any sign)?
    if q <= 0: return None
    n = 0
    while q > 1: q /= base; n += 1
    while q < 1: q *= base; n -= 1
    return n if q == 1 else None

def member(V, centre, d=1, cap=200000):
    """Is V in the grand orbit of centre?  centre 'M': (-d,d) (binary coord fixed at -d);
    centre 'Mp': (1,4), d=1 (binary coord on the cycle 1,2).  Uses only the integer orbit of V2 and
    the width D=V3-V2, which is multiplied by 3/2 (odd) or 1/2 (even).  Returns (bool, evens, odds)."""
    x = V[0]; D = V[1]-V[0]
    if x.denominator != 1: raise ValueError("V2 not an integer")
    x = x.numerator; e = k = 0
    target = -d if centre == 'M' else 1
    stops = {-1:0, -5:0, -17:0} if centre == 'M' and d == 1 else {}
    seen = 0
    while x != target:
        if centre == 'M' and (x >= 0 or (x in stops and x != target)): return (False, e, k)
        if centre == 'Mp' and x <= 0: return (False, e, k)
        if x % 2: x = (3*x+d)//2; k += 1
        else: x //= 2; e += 1
        seen += 1
        if seen > cap: return (False, e, k)
    Dt = D * Fr(3**k, 2**(e+k))
    if centre == 'M':   ok = is_pow(Dt/(2*d), Fr(3, 2)) is not None
    else:               ok = is_pow(Dt/3, Fr(4, 3)) is not None   # a power of 3/4 iff a power of 4/3
    return (ok, e, k)

def test_out(P, p, a, b):
    r = (P[0].numerator * pow(P[0].denominator, -1, 2**p)) % (2**p) if p else 0
    return tuple(Fr(3**a)*(c - r)/2**p + b for c in P), r

def Rs(maxR): return [R for R in range(2, maxR+1, 2) if R % 3]

def secA(maxR):
    for R in Rs(maxR):
        P = U(R); ks = []
        assert odd2(P[0]) and P[1].denominator == 1 and P[1].numerator % 3
        for _ in range(R): P, o = step(P); ks.append(o)
        assert P == (Fr(-1), Fr(1)) and ks == [1]+[0]*(R-1), R
        for l in range(1, 6):
            P, o = step(P); assert o == 1 and P == (Fr(-1), 2*Fr(3, 2)**l - 1)
    print("A: U_R -> M=(-1,1) in exactly R steps (1 odd, R-1 even), T^l M=(-1,2(3/2)^l-1): %d values of R <= %d OK" % (len(Rs(maxR)), maxR))

def bmin(R, p, a, pos=False):
    eps = 1 if p % 2 == 0 else 2
    if pos: return (4**(a-1)-3**(a-1))*2**(R-p) + eps*3**(a-1)
    return (3**(a-1)-2**(a-1))*2**(R-p) + eps*3**(a-1)

def secB(maxR, pos=False):
    name = "U'" if pos else "U"; cen = 'Mp' if pos else 'M'
    nb = nr = nsharp = 0
    for R in Rs(maxR):
        if pos and R % 6 == 4: continue
        P = Up(R) if pos else U(R)
        for q in (1, 2, 3, 5, 10, 40, 200, 1000):           # band members: p=0, a=q+1, b=1
            V, _ = test_out(P, 0, q+1, 1)
            ok, e, k = member(V, cen)
            assert not ok
            if not pos:
                assert V[0] < 0 and -V[0] > 2**(R+q) and (V[0] != -1)
            nb += 1
        for _ in range(12):                                   # random bounded leaves below the threshold
            p = random.randrange(0, R-1); a = random.randrange(2, 14)
            bm = bmin(R, p, a, pos)
            b = random.choice([1, 2, 5, random.randrange(1, bm), bm-1, bm-2])
            if b < 1: continue
            V, r = test_out(P, p, a, b)
            ok, e, k = member(V, cen)
            assert not ok, (R, p, a, b)
            nr += 1
            V, r = test_out(P, p, a, bm)                      # at the threshold the test passes
            ok, e, k = member(V, cen)
            assert ok and k == 0 and e == (R-p+a-1 if not pos else R-p+2*a-2), (R, p, a, bm, ok, e, k)
            nsharp += 1
    print("B(%s): band tests (p=0,a=q+1,b=1) all opposite: %d; random leaves with b<b_min opposite: %d; b=b_min agrees (exact threshold): %d; R<=%d" % (name, nb, nr, nsharp, maxR))
    # exhaustive small scan: smallest passing b equals b_min
    cnt = 0
    for R in Rs(14):
        if pos and R % 6 == 4: continue
        P = Up(R) if pos else U(R)
        for p in range(0, R-1):
            for a in (2, 3, 4):
                bm = bmin(R, p, a, pos)
                if bm > 1500: continue
                first = next(b for b in range(1, bm+1) if member(test_out(P, p, a, b)[0], cen)[0])
                assert first == bm, (R, p, a, first, bm); cnt += 1
    print("B(%s): exhaustive scan b=1..b_min, smallest agreeing b is exactly b_min in %d cases (R<=14)" % (name, cnt))

def secC(L=14, J=24):
    """backward enumeration of the component of M: all W with T^j W = T^l M, l<=L, j<=J."""
    tot = 0; minD = None; minW3 = None; maxW2 = None
    for l in range(L+1):
        tip = (Fr(-1), 2*Fr(3, 2)**l - 1)
        level = {tip: 0}                                   # point -> number of odd steps used
        for j in range(1, J+1):
            nxt = {}
            for (x2, x3), k in level.items():
                nxt[(2*x2, 2*x3)] = k
                y3 = (2*x3-1)/3
                if y3.denominator % 3: nxt[((2*x2-1)/3, y3)] = k+1
            level = nxt
            for (x2, x3), k in level.items():
                D = x3-x2
                assert D == 2*Fr(2)**(j-l)*Fr(3)**(l-k)
                assert D >= 2 and x3 > 0 and x2 <= -1, ((x2, x3), j, l, k)
                assert x3+1 <= D
                tot += 1
                minD = D if minD is None else min(minD, D)
                minW3 = x3 if minW3 is None else min(minW3, x3)
                maxW2 = x2 if maxW2 is None else max(maxW2, x2)
    print("C: %d points W with T^j W=T^l M (l<=%d, j<=%d): W3-W2=2*2^(j-l)*3^(l-k) and >=2, W3>0, W2<=-1, W3+1<=W3-W2 all hold; min width %s, min W3 %s, max W2 %s" % (tot, L, J, minD, minW3, maxW2))

def secD(maxR, maxRnat):
    for R in Rs(maxR):
        for name, P0 in (("U", U(R)), ("U'", Up(R))):
            if name == "U'" and R % 6 == 4: continue
            P = P0; walk = 0; hit = {}
            for j in range(1, 3*R+60):
                P, o = step(P); walk += 2*o-1
                for H in (1, 2, 5, 10):
                    if walk == 2*H and H not in hit: hit[H] = j
            if name == "U":
                assert hit == {H: 2*R+2*H-2 for H in (1, 2, 5, 10)}, (R, hit)
            else:
                assert hit == {}, (R, hit)
    print("D: first j with 2k_j-j=2H (H=1,2,5,10): at U_R it is j=2R+2H-2 for every R<=%d; at U'_R it never occurs (walk max 1; orbit periodic after R steps)" % maxR)
    # natural-intercept tests: read p digits, output T^p u + (3^(k+i)-3^k) z, i>=1 -- every p
    c = 0
    for R in Rs(maxRnat):
        for name, P0, cen in (("U", U(R), 'M'), ("U'", Up(R), 'Mp')):
            if name == "U'" and R % 6 == 4: continue
            P = P0; k = 0
            for p in range(1, 2*R+12):
                P, o = step(P); k += o
                r = (P0[0].numerator * pow(P0[0].denominator, -1, 2**p)) % (2**p)
                z = tuple((cc - r)/2**p for cc in P0)
                for i in (1, 2, 3, 7):
                    V = tuple(P[t] + (3**(k+i)-3**k)*z[t] for t in (0, 1))
                    ok, e, kk = member(V, cen)
                    assert not ok, (name, R, p, i)
                    c += 1
                V0 = tuple(P[t] for t in (0, 1)); assert member(V0, cen)[0]
    print("D: natural-intercept tests y=3^(k_p+i) z + T^p r0, i in {1,2,3,7}, every clock p=1..2R+11: all opposite at U_R and at U'_R (%d tests, R<=%d); i=0 agrees" % (c, maxRnat))
    vals = set()
    for R in Rs(maxR):
        a = U(R); vals.add((v(2, (a[0]+1).numerator), ))
        assert v(3, (a[1]+1).numerator) == v(3, R-1)
    print("D: v_2(U_2+1)=%s for all R; v_3(U_3+1)=v_3(R-1); on T^l M: v_2(x2+1)=infinity, v_3(x3+1)=l" % sorted(vals))

def secF(maxR):
    n = 0
    for R in Rs(maxR):
        if R % 6 == 4: continue
        P = Up(R); assert P[0].denominator == 1 and P[1].denominator == 1 and P[1].numerator % 3 and P[0] > 0
        for _ in range(R): P, o = step(P)
        assert P == (Fr(1), Fr(4)); n += 1
        for s in range(1, 5):
            P, _ = step(P); P, _ = step(P); assert P == (Fr(1), 1+3*Fr(3, 4)**s)
        P = Up(R)
    print("F: U'_R=((2^R-1)/3,(2^(R+2)-1)/3), two positive integers, reaches M'=(1,4) in R steps; T^(2s)M'=(1,1+3(3/4)^s): %d values of R<=%d" % (n, maxR))

def secG(maxR):
    for d in (5, 7, 11, 13):
        c = 0
        for R in Rs(maxR):
            P = U(R, d)
            Q = P
            for _ in range(R): Q, o = step(Q, d)
            assert Q == (Fr(-d), Fr(d))
            for (p, a, b) in [(0, 2, 1), (0, 6, 1), (0, 6, d), (4, 3, 7), (min(10, R-2), 9, 3**5)]:
                if b >= d*(3**(a-1)-2**(a-1))*2**(R-p): continue
                V, r = test_out(P, p, a, b)
                ok, e, k = member(V, 'M', d)
                assert not ok, (d, R, p, a, b); c += 1
        print("G: world 3x+%d: d*U_R reaches (-d,d) in R steps and is opposite to every tested output (%d tests, R<=%d)" % (d, c, maxR))
    # world 3x-1 is the reflection: (x2,x3)->(-x2,-x3) conjugates T_1 and T_{-1}
    for R in Rs(maxR):
        P = tuple(-c for c in U(R)); Q = P
        for _ in range(R): Q, o = step(Q, -1)
        assert Q == (Fr(1), Fr(-1))
    print("G: world 3x-1: -U_R=((2^R+1)/3,-(2^R-1)/3) reaches (1,-1) in R steps (reflection of A), R<=%d" % maxR)

if __name__ == "__main__":
    import time; t=time.time()
    for f, args in ((secA,(400,)),(secB,(400,)),(secC,()),(secD,(400,60)),(secF,(400,)),(secB,(400,True)),(secG,(100,))):
        f(*args); print("   [%.0fs]" % (time.time()-t), flush=True)
