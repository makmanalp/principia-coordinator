"""Own replay (Pandoro49) of the 981-row table of n-2fa50d21bb (anchor27.csv, read as data only).
Row [a,d,b,h,c,s]: n=a+dt, w=b+ht, m=c+st (t>=0)."""
import sys, random; sys.path.insert(0, '.')
from core import T, adv, v2
from fractions import Fraction
rows = [list(map(int, l.split(','))) for l in open(sys.argv[1]).read().split() if l.strip()]
assert len(rows) == 981
nb0 = 0; maxe = maxf = 0; minodd = 99; maxratio = Fraction(0)
classes = {0: [], 1: [], 2: []}
for a, d, b, h, c, s in rows:
    e = v2(d); assert d == 3 << e and e >= 2
    assert 0 < a <= d and a % 4 == 3
    assert 0 < c < a and 0 < s <= d
    classes[a % 3].append((a % (1 << e), e))
    g = v2(s)
    N = adv(a, d, e)
    maxe = max(maxe, e)
    if b == 0:
        assert h == 0; nb0 += 1
        M = adv(c, s, g); assert N[:2] == M[:2]
        continue
    assert b % 2 == 1 and h % 2 == 0 and h > 0
    f = v2(h); maxf = max(maxf, f)
    U = adv(27*b+2, 27*h, f); assert U[:2] == N[:2]
    Wl = adv(b, h, f); M = adv(c, s, g); assert Wl[:2] == M[:2]
    assert Wl[2] >= 4 and Wl[3] > 2          # >=4 odd steps, every value >2 (t=0 is the minimum)
    minodd = min(minodd, Wl[2])
    assert b < 16384*a and h <= 16384*d
    maxratio = max(maxratio, Fraction(max(b, 1), a), Fraction(h, d))
# coverage of 3 mod 4: for each residue mod 3, prefix-free dyadic classes with Kraft sum 1/4
for r, L in classes.items():
    L.sort(key=lambda z: z[1])
    seen = {}
    for res, e in L:
        for e2 in range(2, e+1):
            assert (res % (1 << e2), e2) not in seen, ('overlap', r, res, e)
        seen[(res, e)] = 1
    assert sum(Fraction(1, 1 << e) for _, e in L) == Fraction(1, 4), r
print('981 rows ok; b=0 rows', nb0, '; lower progressions', 981-nb0, '; max e', maxe, 'max f', maxf,
      '; min low odd', minodd, '; max w/n coefficient ratio', float(maxratio))
# pointwise: random n=3 mod 4, direct iteration
random.seed(7); cnt = 0
for bits in (12, 30, 64, 200, 400):
    for _ in range(2000):
        n = (random.getrandbits(bits) << 2) | 3
        hit = [r for r in rows if (n - r[0]) % r[1] == 0 and n >= r[0]]
        assert len(hit) == 1, (n, len(hit))
        a, d, b, h, c, s = hit[0]; t = (n - a)//d
        w = b + h*t; m = c + s*t; e = v2(d); g = v2(s)
        nn = n
        for _ in range(e): nn = T(nn)
        mm = m
        for _ in range(g): mm = T(mm)
        assert 0 < m < n
        if b == 0: assert nn == mm; cnt += 1; continue
        f = v2(h); assert w % 2 == 1 and w < 16384*n
        ww = w; zz = 27*w+2
        assert T(T(36*w+2)) == zz
        for _ in range(f): ww = T(ww); zz = T(zz)
        assert ww == mm and zz == nn; cnt += 1
print('pointwise', cnt, 'random least-failure candidates ok')
