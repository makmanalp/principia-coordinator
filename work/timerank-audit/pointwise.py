"""Pointwise cross-check (Pandoro49): for every x outside E up to a bound (and random large x),
apply the move rules of n-dab333c843 + n-587ae2061b (re-implemented from prose), then check with
ACTUAL orbits: the matched arms share a value > 2, and for EACH orientation i (arm i of x taken
as the successful one) the rank (o+2i+Phi, Phi, h, x) of y is strictly smaller.
All actual integers reach 1, so o,h are defined on both arms; the test is that the inequality holds
whichever arm is called successful."""
import sys, random; sys.path.insert(0, '.')
from core import T, adv, v2, orbit_to_one, phi
from replay28 import rows as ROWS28, kval

OLD18=[[3,4,[1,1,1,0]],[6,4,[3,3,0,0]],[15,4,[736,8,1,0]],[7,5,[88,7,1,0]],[11,5,[34,5,1,0]],[18,5,[9,4,0,0]],[23,5,[26,2,2,0]],[30,5,[46,4,1,0]],[14,6,[2,0,2,1]],[27,6,[62,4,2,0]],[34,6,[3,1,1,0]],[46,6,"merge"],[2,7,[2,5,1,0]],[59,7,"merge"],[123,7,[26,0,3,1]],[194,8,[110,4,2,0]],[66,9,"merge"],[322,9,[17,0,3,1]]]

def inE(x):
    if x % 4 or x % 64 == 40: return False
    j = v2(x)
    if j % 2 == 0: return True
    b = (j-1)//2; v = x >> j
    z = 3**(b+1)*v+1; r = v2(z); u = z >> r
    return (3**r*u) % 4 == 1

from collections import Counter as _C
RULE=_C()
def moves(x):
    r=_moves(x); return r
def _moves(x):
    """list of (y, j) candidate moves: y's arm i^j is matched to x's arm i. 'merge' -> None"""
    if x % 64 == 40:
        return [((x-8)//32, 0, 5)] if x > 40 else 'direct'
    if x % 4 in (2, 3) and x % 16 != 10:
        for s, e, rc in OLD18:
            if x % (1 << e) == s % (1 << e):
                if rc == 'merge': return None
                z, f, k, sw = rc
                t = (x - s) >> e
                return [(z + (3**k << f)*t, sw, e-f)]
        raise AssertionError(('no old row', x))
    if x % 16 == 10:
        q = x//2; z = 3*q+1; a = v2(z); vv = z >> a; W = 3**a*vv
        if W % 4 == 3: return [(q, 0, 1)]
        return [((q-1)//4, 0, 3)] if q > 1 else 'direct'
    if x % 2 == 1:
        if x == 1: return 'direct'
        z = 3*x+1; a = v2(z); vv = z >> a; N = 3**(a+1)*vv
        tab = {5: (3, 0), 13: (3, 0), 7: (3, 1), 15: (3, 1), 3: (4, 0), 9: (4, -1)}
        if N % 16 in tab:
            jj = tab[N % 16][1]; bb = a+1+jj
            RULE['rule2']+=1
            return [(vv << (2*bb-1), 0, a-(2*bb-1))]
        k = kval(x)
        if k <= 7:
            for (x0, e, b, t0, proof) in ROWS28:
                S = 3**b << e
                if x % S == x0 % S and x >= x0 + S*t0:
                    t = (x - x0)//S
                    if proof[0] != 'split': hits = [proof]
                    else:
                        Z = 9*x+2
                        for _ in range(e): Z = T(Z)
                        w = (Z-2)//3; d = v2(w+1); W = 3**d*((w+1) >> d)
                        hits = [proof[2]] if W % 4 == 3 else [proof[3]]
                    out = []
                    for (y, f, p, jj) in hits:
                        s = 3**(b+p) << f
                        out.append((y + s*(t - t0), jj, e-f))
                    RULE['rows28']+=1
                    return out
            if x == 1: return 'direct'
            raise AssertionError(('no row', x))
        m = a + (0 if N % 16 == 1 else 2)
        W = vv << m
        RULE['k>=8']+=1
        return [((1024*W-64)//3, 0, a-m-10)]
    # x = 2*4^b v, b>=1, rule 3 when 3^r u = 3 mod 4
    jx = v2(x); b = (jx-1)//2; vv = x >> jx
    RULE['rule3']+=1
    return [(vv << (2*b), 0, 1)]

def stats(n):
    r = orbit_to_one(n); assert r is not None; return r  # (h,o)

def orbit_set(n, cap=5000):
    s = {}; i = 0
    while n not in s and i < cap:
        s[n] = i; n = T(n); i += 1
    return s

def related(a, b, D):
    """True if T^al(a) = T^(al-D)(b) > 2 for some al (clock offset D fixed)."""
    A = [a]
    while A[-1] > 2 and len(A) < 20000: A.append(T(A[-1]))
    Bs = [b]
    while Bs[-1] > 2 and len(Bs) < 20000: Bs.append(T(Bs[-1]))
    for al in range(max(D, 0), len(A)):
        be = al - D
        if be < len(Bs) and A[al] == Bs[be] and A[al] > 2: return True
    return False

TINY=[]
def check(x):
    if inE(x): return 'E'
    mv = moves(x)
    if mv is None: return 'merge'          # both arms of x join: no disagreement possible
    if mv == 'direct':
        for y in (x, 9*x+2): stats(y)
        return 'direct'
    Xa = [x, 9*x+2]
    ok_any = False; fails = []
    for (y, j, D) in mv:
        Ya = [y, 9*y+2]
        good = True
        for i in (0, 1):
            if not related(Xa[i], Ya[i ^ j], D): good = False; break
        if not good:
            continue        # this neighbour alternative does not apply at this x
        for i in (0, 1):
            hx, ox = stats(Xa[i]); hy, oy = stats(Ya[i ^ j])
            kx = (ox+2*i+phi(x), phi(x), hx, x); ky = (oy+2*(i ^ j)+phi(y), phi(y), hy, y)
            if not ky < kx: fails.append((x, y, i, kx, ky))
        ok_any = True
    if not ok_any:
        # contact <=2 can only happen at tiny x: record it; both arms of x reach 1 there
        for y in Xa: stats(y)
        TINY.append(x)
        return 'tinycontact'
    assert not fails, fails
    return 'move'

if __name__ == '__main__':
    from collections import Counter
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    c = Counter(check(x) for x in range(1, B+1))
    print('all x <=', B, dict(c))
    random.seed(13)
    c2 = Counter()
    for bits in (40, 80, 160):
        for _ in range(1500):
            x = random.getrandbits(bits) | 1 << (bits-1)
            c2[check(x)] += 1
    # forced large-k odd x (k>=8) and x=40 mod 64, rule-3 layer
    for _ in range(300):
        a = random.randint(2, 30); vv = random.getrandbits(60) | 1
        z = vv << a
        if (z-1) % 3: continue
        x = (z-1)//3
        if x % 2 == 1: c2['forced:' + check(x)] += 1
    print('random', dict(c2)); print('rules fired', dict(RULE)); print('tiny-contact x:', TINY[:40], len(TINY))
