#!/usr/bin/env python3 -I
"""Checks for the shell 2^K || b+12, b = 100 mod 3^M (exact integers).
 prefix : forced first K steps of both arms; no Side point with clock <= K (M>=3)
 depth  : largest 3-adic depth v3(y-eps) (y>eps) seen on any arm point, vs the 24 needed
 wide   : Covered decision for the least `cnt` naturals, K0..K1, M0..M1
 inside : an explicit Covered member of a shell via covered_of_clocks (integer centre)
 bound  : integer-centre bound b > 2^(K-1)(3^(K-4)-1)
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from covered import T, D, orbit, hits, covered, shell

def v3(n):
    j = 0
    while n and n % 3 == 0: n //= 3; j += 1
    return j

def prefix(K0, K1, M0, M1, cnt):
    n = 0
    for K in range(K0, K1+1):
        for M in range(M0, M1+1):
            for b in shell(K, M, cnt):
                m = (b+12)//2**K; X = (b+12)//16
                x = b; lo = []
                for t in range(K+1): lo.append(x); x = T(x)
                assert lo[:5] == [b, b//2, b//4, -4+6*X, -2+3*X]
                for i in range(1, K-3): assert lo[4+i] == 3**i*2**(K-4-i)*m - 1
                assert lo[K] == 3**(K-4)*m - 1
                x = 9*b-1; z = -109; hi = []
                for t in range(K+1):
                    hi.append(x); assert (x - z) % 2**(K-t) == 0 and (x-z) > 0
                    x = T(x); z = T(z)
                assert z in (-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34)
                for y in lo + hi:
                    assert not (y % D in (1, 2) and y > 2), (K, M, b, y)
                n += 1
    print("prefix ok on %d naturals: T^K(b)=3^(K-4)m-1, upper arm shadows -109 into the -17 cycle, no Side point at clock <= K" % n)

def depth(K0, K1, M0, M1, cnt):
    best = {1: (0,), 2: (0,)}; npts = 0
    for K in range(K0, K1+1):
        for M in range(M0, M1+1):
            for b in shell(K, M, cnt):
                for arm, x in (("lo", b), ("hi", 9*b-1)):
                    for t, y in enumerate(orbit(x)):
                        npts += 1
                        for e in (1, 2):
                            if y > e:
                                d = v3(y-e)
                                if d > best[e][0]: best[e] = (d, K, M, b, arm, t)
    print("points examined:", npts)
    for e in (1, 2): print("eps=%d max v3(y-eps) = %d at (K,M,b,arm,t)=%s  (a Side point needs >= 24)" % (e, best[e][0], best[e][1:]))

def wide(K0, K1, M0, M1, cnt):
    tot = cov = hit = 0
    for K in range(K0, K1+1):
        for M in range(M0, M1+1):
            for b in shell(K, M, cnt):
                v, info = covered(b); assert v is not None
                tot += 1; cov += bool(v); hit += (info['hl'] > 0) + (info['hh'] > 0)
                if v: print("COVERED", K, M, b, info)
    print("wide K=%d..%d M=%d..%d least %d: naturals=%d covered=%d arms_with_hit=%d" % (K0, K1, M0, M1, cnt, tot, cov, hit))

def inside(K, M):
    a = shell(K, M, 1)[0]
    A, B = len(orbit(a)), len(orbit(9*a-1))
    mx = max(A, B); g = mx + 48
    while not (32500 + 2**50*9*3**(mx+3)) * 3**(g//2) < 2**g: g += 1
    w = 3**M
    b = a + 2**g*w
    assert (b+12) % 2**K == 0 and ((b+12)//2**K) % 2 == 1 and b % 3**M == 100 % 3**M and b % 576 == 244
    v, info = covered(b)
    print("K=%d M=%d centre a=%d (clocks A=%d B=%d), covered_of_clocks threshold g=%d; b=a+2^g*3^M has %d bits; decision: Covered=%s witness(t,eps,t',eps')=%s" % (
        K, M, a, A, B, g, b.bit_length(), v, info['wit'][:4]))
    print("   bound check: 2^(K-1)(3^(K-4)-1) has %d bits < b" % ((2**(K-1)*(3**(K-4)-1)).bit_length()))
    # just below the threshold of the theorem: g-? not claimed
if __name__ == "__main__":
    f = sys.argv[1]; args = list(map(int, sys.argv[2:]))
    globals()[f](*args)
