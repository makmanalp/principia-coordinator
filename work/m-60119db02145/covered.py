#!/usr/bin/env python3 -I
"""Exact decision of Row224TwoAnchorDescent.Covered b when both arms reach 1.

Definitions copied from Collatz/Community/Ledger/Row224TwoAnchorDescent.lean:
  up v = 2548 + 2^48*(9v);  flip v = 32500 + 2^50*(9v);  delta v = 3^24 v
  Side b w x := exists t k, (forall i<k, up(3^i w) < b) and
       (T^t x = 1 + delta(3^k w)  or  (T^t x = 2 + delta(3^k w) and flip(3^k w) < b))
  Covered b := exists w>0, Side b w b and Side b w (9b-1)
A Side point is y = eps + 3^24*u with u = 3^k w > 0.  For a pair of points
(u,eps),(u',eps') a common w exists iff u/u' is a power of 3; taking w = min(u,u')
is optimal: the caps of a side depend only on its own u (largest helper up(u/3),
needed iff k>=1 for that w; flip(u) iff eps=2), and a smaller w only adds caps.
"""
import sys
D = 3**24
def T(n): return n//2 if n % 2 == 0 else (3*n+1)//2
def up(v): return 2548 + 2**48*9*v
def flip(v): return 32500 + 2**50*9*v

def orbit(x, cap=10**6):
    out = []
    t = 0
    while x != 1:
        out.append(x); x = T(x); t += 1
        if t > cap: return None
    return out            # points before the first visit of 1 (1,2 give w=0 only)

def hits(orb):
    h = []
    for t, y in enumerate(orb):
        r = y % D
        if r in (1, 2) and y > r:
            h.append((t, r, (y-r)//D))
    return h

def pow3ratio(a, b):
    """return j>=0 with max = 3^j*min, else None"""
    lo, hi = (a, b) if a <= b else (b, a)
    if hi % lo: return None
    q, j = hi//lo, 0
    while q % 3 == 0: q //= 3; j += 1
    return j if q == 1 else None

def side_ok(b, u, eps, w):
    k = 0; q = u//w
    while q > 1: q //= 3; k += 1
    if k >= 1 and not up(u//3) < b: return False
    if eps == 2 and not flip(u) < b: return False
    return True

def covered(b):
    """returns (verdict, info). verdict None if an arm did not reach 1 in cap."""
    lo, hi = orbit(b), orbit(9*b-1)
    if lo is None or hi is None: return None, {}
    hl, hh = hits(lo), hits(hi)
    wit = None
    for (t, e, u) in hl:
        for (t2, e2, u2) in hh:
            if pow3ratio(u, u2) is None: continue
            w = min(u, u2)
            if side_ok(b, u, e, w) and side_ok(b, u2, e2, w):
                wit = (t, e, t2, e2, w); break
        if wit: break
    return wit is not None, dict(lo=len(lo), hi=len(hi), hl=len(hl), hh=len(hh), wit=wit,
                                 merged=bool(set(lo[-200:]) & set(hi[-200:])) )

def shell(K, M, count):
    """least `count` naturals b with 2^K || b+12 and b = 100 mod 3^M"""
    mod = 3**M
    m0 = (112 * pow(2**K, -1, mod)) % mod
    out = []; m = m0
    while len(out) < count:
        if m % 2 == 1 and m > 0: out.append(2**K*m - 12)
        m += mod
    return out

def first_below(b, orb):
    """first clock t with T^t(b) < 3^23*b/2^48 (necessary for a non-meeting witness)"""
    for t, y in enumerate(orb):
        if y * 2**48 < 3**23 * b: return t
    return len(orb)

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "controls":
        for r in (1, 2, 5, 12345):
            b = 3700 + 2**85*r
            print("clash 3700+2^85*%d" % r, covered(b))
        # covered_of_clocks: a + 2^g w, g large
        for a in (244, 2548, 820):
            A, B = len(orbit(a)), len(orbit(9*a-1))
            g = 8*max(A, B) + 300
            print("lift a=%d A=%d B=%d g=%d" % (a, A, B, g), covered(a + 2**g*7)[0])
        for b in (244, 820, 1396, 3700, 100, 2548+576*5):
            print("small", b, covered(b)[0])
    elif mode == "shells":
        K0, K1, M0, M1, cnt = map(int, sys.argv[2:7])
        tot = cov = anyhit = 0
        for K in range(K0, K1+1):
            stat = []
            for M in range(M0, M1+1):
                for b in shell(K, M, cnt):
                    assert (b+12) % 2**K == 0 and (b+12)//2**K % 2 == 1 and b % 3**M == 100 % 3**M and b % 576 == 244
                    v, info = covered(b)
                    assert v is not None
                    tot += 1; cov += bool(v)
                    anyhit += (info['hl'] > 0) + (info['hh'] > 0)
                    lo = orbit(b)
                    assert lo[K] == 3**(K-4)*((b+12)//2**K) - 1
                    stat.append((info['lo'], info['hi'], first_below(b, lo), first_below(b, orbit(9*b-1))))
                    if v: print("COVERED", K, M, b, info)
            n = len(stat)
            print("K=%d n=%d stop_lo min/avg/max=%d/%.0f/%d stop_hi=%d/%.0f/%d  first<b/2^11.55 lower min/avg=%d/%.0f upper min/avg=%d/%.0f" % (
                K, n, min(s[0] for s in stat), sum(s[0] for s in stat)/n, max(s[0] for s in stat),
                min(s[1] for s in stat), sum(s[1] for s in stat)/n, max(s[1] for s in stat),
                min(s[2] for s in stat), sum(s[2] for s in stat)/n, min(s[3] for s in stat), sum(s[3] for s in stat)/n), flush=True)
        print("TOTAL naturals=%d covered=%d arms_with_any_residue_hit=%d" % (tot, cov, anyhit))
