# replay.py -- Dingus117. Exact-integer / exact-rational replays of the finite identities in
# anton's n-012906d32a ("The square-root bound for one pair", P1) and n-221245c85d ("Weighting the
# disagreement sum", P2). Our own code, stdlib only; nothing from the attachments was run.
from fractions import Fraction as Fr
import random, math
random.seed(117)
def T(n, d=1): return n // 2 if n % 2 == 0 else (3 * n + d) // 2
def run(n, steps, d=1):
    J = 0
    for _ in range(steps):
        J += n & 1; n = T(n, d)
    return n, J
def v2(n):
    c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
ok = {}
# P1 p.2/p.6: forced prefix. 2^(H-1) | X=27t+d  =>  T^(H-1)X = x, T^(H-1)(3X-d) = 3^H x - d, gap 1..H. Worlds 1, -1, 5.
c = 0
for d in (1, -1, 5):
    for H in range(1, 13):
        for _ in range(200):
            m = random.randrange(1, 10**9); x = m
            X = x << (H - 1)
            if (X - d) % 27: continue
            Y = 3 * X - d; a, b = X, Y; g = 1
            for i in range(H - 1):
                g += (b & 1) - (a & 1); a = T(a, d); b = T(b, d); assert g == i + 2
            assert a == x and b == 3**H * x - d; c += 1
ok['P1 forced prefix (x, 3^H x - d), gaps 1..H, worlds 1,-1,5'] = c
# P1 p.5: offset identity for the real rotation. X=Am+B, Y=3^H X+D, m=4^r z+e, x=X+xi (xi rational in [0,A)),
# c=3^(H+r)/4^r, U1=T^(2r)Y, U2=floor(c x): U1 - 3^(p-r) U2 = 3^(p-r)({cx} + c(D/3^H - xi)) + V,
# slopes in z are 3^(H+p)A and 3^(H+r)A, p ~ Bin(2r,1/2) over e, and |u|/3^h <= 1 + (4/3)(D0+A) + V.
c = 0; A = 27
for H in (1, 2, 3, 4):
    th = math.log(3) / math.log(4 / 3)
    for r in {int(th * H), int(th * H) + 1}:
        cc = Fr(3**(H + r), 4**r)
        if not (Fr(3, 4) <= cc <= Fr(4, 3)): continue
        for (B, D) in ((7, -1), (0, 5), (26, -3**H)):
            D0 = Fr(abs(D), 3**H)
            hist = {}
            es = range(4**r) if 4**r <= 4096 else random.sample(range(4**r), 600)
            for e in es:
                X0 = A * e + B; Y0 = 3**H * X0 + D
                y, p = run(Y0, 2 * r); V = y - Fr(3**p * Y0, 4**r); assert V >= 0
                hist[p] = hist.get(p, 0) + 1
                for z in (random.randrange(1, 10**6), random.randrange(1, 10**6)):
                    m = 4**r * z + e; X = A * m + B; Y = 3**H * X + D
                    U1, p1 = run(Y, 2 * r); assert p1 == p
                    assert U1 == 3**(H + p) * A * z + y            # slope 3^(H+p) A in z
                    xi = Fr(random.randrange(0, 27 * 64), 64); x = X + xi
                    U2 = (cc * x).numerator // (cc * x).denominator; frac = cc * x - U2
                    assert U2 - 3**(H + r) * A * z == (cc * (X0 + xi)).numerator // (cc * (X0 + xi)).denominator
                    lhs = U1 - Fr(3**p, 3**r) * U2
                    assert lhs == Fr(3**p, 3**r) * (frac + cc * (D0 * (1 if D > 0 else -1) - xi)) + V
                    h = abs(p - r)
                    u = lhs if p >= r else -lhs * 3**h           # upper = 3^h lower + u
                    assert u.denominator == 1 and abs(u) <= 3**h * (1 + Fr(4, 3) * (D0 + A) + V)
                    c += 1
            if 4**r <= 4096:
                for p, cnt in hist.items(): assert cnt == math.comb(2 * r, p) * 1  # exact binomial multiplicity
ok['P1 p.5 offset identity, slopes, bound on |u|/3^h, Bin(2r,1/2) multiplicities'] = c
# P1 p.7: at first contact t (slope gap 0): G = T^tY - T^tX = L_X D/3^H + V_Y - V_X.
c = 0
for H in (1, 2, 3, 5):
    for _ in range(4000):
        x = 27 * random.randrange(2**40, 2**41) + random.randrange(27); D = -1; y = 3**H * x + D
        a, b, ja, jb = x, y, 0, 0
        for t in range(1, 400):
            ja += a & 1; jb += b & 1; a = T(a); b = T(b)
            if H + jb - ja == 0:
                LX = Fr(3**ja, 2**t); VX = a - LX * x; VY = b - Fr(3**jb, 2**t) * y
                assert b - a == LX * Fr(D, 3**H) + VY - VX and VX >= 0 and VY >= 0; c += 1; break
ok['P1 p.7 value gap at first contact'] = c
# P1 p.8: at heights j>0, no jump for r bits <=> (3^j-1)x+u = 0 mod 2^r; v2(3^j-1) = 1 (j odd), 2+v2(j) (j even).
for j in range(1, 3000): assert v2(3**j - 1) == (1 if j % 2 else 2 + v2(j))
c = 0
for _ in range(3000):
    j = random.randrange(1, 12); x = random.randrange(1, 2**30); u = random.randrange(-50, 50); y = 3**j * x + u
    if y <= 0: continue
    r = random.randrange(1, 12); a, b, same = x, y, True
    for _ in range(r):
        if (a & 1) != (b & 1): same = False
        a = T(a); b = T(b)
    assert same == ((y - x) % 2**r == 0); c += 1
ok['P1 p.8 waiting rule and v2(3^j-1)'] = c
# P2 p.2: |T^n x - floor(Y_J)| <= V + 2 with Y_j = 3^j x'/2^n for real x' in [x, x+1); and the three adjacency rules.
c = 0
for _ in range(20000):
    n = random.randrange(2, 40); x = random.randrange(2**80, 2**81); y, J = run(x, n)
    V = y - Fr(3**J * x, 2**n); xr = x + Fr(random.randrange(64), 64); YJ = Fr(3**J, 2**n) * xr
    assert V >= 0 and abs(y - YJ.numerator // YJ.denominator) <= V + 2; c += 1
ok['P2 p.2 output within V+2 of floor(Y_J)'] = c
def vis5(n):
    while n not in (1, 2, 5): n = T(n)
    return n == 5
c = 0
for v in range(3, 200000):
    f = vis5
    assert f(2 * v) == f(v) and f(2 * v + 1) == f(3 * v + 2)
    # a change between f(v) and f(3v+j) needs an adjacent change at 2v, 3v or 3v+1
    adj = (f(2 * v) != f(2 * v + 1)) or (f(3 * v) != f(3 * v + 1)) or (f(3 * v + 1) != f(3 * v + 2))
    for j in (0, 1, 2):
        if f(3 * v + j) != f(v): assert adj
    c += 1
ok['P2 p.2 tripling costs an adjacent change at 2v, 3v or 3v+1 (label visits 5)'] = c
# P2 p.12: P(x)=f(27x+1): T(54x+1)=81x+2; T^2(108x+1)=81x+1; order of 2 mod 81 is 54;
# for gcd(x,3)=1 some 8<=q<=61 has 2^q x = 1 mod 81, and T^q(2^q x + 1) = 3^(q/2)x+1 (q even), 3^((q+1)/2)x+2 (q odd).
c = 0
assert pow(2, 54, 81) == 1 and all(pow(2, e, 81) != 1 for e in (1, 2, 3, 6, 9, 18, 27))
for x in range(1, 3000):
    assert T(54 * x + 1) == 81 * x + 2 and T(T(108 * x + 1)) == 81 * x + 1
    if x % 3:
        qs = [q for q in range(8, 62) if (pow(2, q, 81) * x) % 81 == 1]; assert len(qs) == 1
    for q in range(1, 30):
        out, _ = run(2**q * x + 1, q)
        assert out == (3**(q // 2) * x + 1 if q % 2 == 0 else 3**((q + 1) // 2) * x + 2)
    c += 1
ok['P2 p.12 identities'] = c
# Control: 3x+5 with label [5 | n]. The line of P1 that fails is p.5, first term: F(x)=f(floor x) against f(X)
# on the cell X <= x < X+27 (offsets 0..26). Exact share of (X, j) with different labels over one period.
diff = sum(((X % 5 == 0) != ((X + j) % 5 == 0)) for X in range(5) for j in range(27))
ok['3x+5 control: share of cell offsets with f(X) != f(X+j), label 5|n (independent of k)'] = Fr(diff, 5 * 27)
# and the offset of the pair itself stays divisible by 5 at contact: G = T^tY - T^tX = 0 mod 5 for (X, 3^H X - 5).
c = 0
for _ in range(4000):
    H = random.randrange(1, 6); x = random.randrange(2**40, 2**41); y = 3**H * x - 5
    a, b, ja, jb = x, y, 0, 0
    for t in range(1, 400):
        ja += a & 1; jb += b & 1; a = T(a, 5); b = T(b, 5)
        if H + jb - ja == 0: assert (b - a) % 5 == 0; c += 1; break
ok['3x+5: value gap at contact divisible by 5 for (x, 3^H x - 5)'] = c
for k, v in ok.items(): print("OK  %s: %s" % (k, v))
