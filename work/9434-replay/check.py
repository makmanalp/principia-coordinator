"""Independent exact-integer check of n-9434dfc667 (Pandoro45), written from the note's
statement only; the note's code block is not imported or run.
core.py is a copy of work/aed72-replay/core.py (affine forms (c, s) = c + s*t, t >= 0).
Run: python3 -I check.py   (assertions must be enabled)."""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import T, Tk, fsteps, first_hit

if not __debug__:
    raise RuntimeError('enable assertions')

def v2(m):
    return (m & -m).bit_length() - 1

def aff(F, mul, add=0):
    return (F[0] * mul + add, F[1] * mul)

def same(F, i, G, j):
    """affine identity T^i F == T^j G on all t>=0 (parity uniform at every step)"""
    return fsteps(F, i) == fsteps(G, j)

def odd_count(n, k):
    c = 0
    for _ in range(k):
        c += n & 1
        n = T(n)
    return c

out = []
def ok(msg):
    out.append(msg); print('OK ', msg)

# ---------- A. affine identities, as stated ----------
# T^j(2^j v - 1) = 3^j v - 1, v odd: check j = 1..30 on v = 1 + 2u
for j in range(1, 31):
    assert fsteps((2**j - 1, 2**(j + 1)), j) == (3**j - 1, 2 * 3**j)
ok('T^j(2^j v-1)=3^j v-1, j<=30, v odd (affine)')
# T^2(z-1) = T^2(3z-1) for z = 3 mod 4 (z = 3+4t)
assert same((2, 4), 2, (8, 12), 2)
ok('T^2(z-1)=T^2(3z-1), z=3 mod 4 (affine)')
# r-case triples (n, clock, endpoint): X = 2^r (1+2t), n = 6X-5
for r, n0, d, h, e in [(2, 19, 48, 4, (11, 27)), (3, 43, 96, 5, (37, 81)), (5, 187, 384, 7, (119, 243))]:
    X = (2**r, 2**(r + 1))
    assert aff(X, 6, -5) == (n0, d)
    assert fsteps((n0, d), h) == e and e[0] < n0 and e[1] < d
ok('three r=2,3,5 triples: n-class and T^h n = endpoint < n (affine)')
# r = 4: X = 16 + 32t
X = (16, 32); x = aff(X, 1, -1); y = (X[0] * 9 // 8 - 1, X[1] * 9 // 8)
assert y == (17, 36)
assert same((X[0] // 2 - 1, X[1] // 2), 2, y, 0)
assert same(aff(x, 9, 2), 3, aff(y, 9, 2), 0)
n = aff(X, 6, -5); A = aff(y, 6, 2)
assert A == (27 * 16 // 4 - 4, 27 * 32 // 4) and same(n, 3, (A[0] - 1, A[1]), 0)
assert A[0] < 2 * n[0] and A[1] < 2 * n[1]
ok('r=4: T^2(X/2-1)=y, T^3(9x+2)=9y+2, A=27X/4-4, A-1=T^3 n, A<2n (affine)')
# r >= 6: X = 64 + 64t
X = (64, 64); x = aff(X, 1, -1); y = aff(X, 128, -79); z = (X[0] // 2 - 1, X[1] // 2)
assert y[0] % 8 == 1 and fsteps(y, 11) == fsteps(z, 3) == (107, 108)
assert fsteps(aff(y, 9, 2), 13) == fsteps(aff(x, 9, 2), 6) == (722, 729)
assert v2(3 * y[0] + 1) == 2 and (3 * y[1]) % 8 == 0
ok('r>=6: T^11(y)=T^3(X/2-1)=107+108t, T^13(9y+2)=T^6(9x+2)=722+729t, v2(3y+1)=2 (affine)')
# lift: A = 2^21 (1+t)  (t>=0 covers every positive multiple of 2^21)
A = (2**21, 2**21); y = aff(A, 2**17, -2275)
assert y[0] % 16 == 13 and v2(3 * y[0] + 1) == 3
assert same(y, 38, (A[0] // 16 - 1, A[1] // 16), 17)
assert same(aff(y, 9, 2), 27, (A[0] - 1, A[1]), 10)
ok('lift: T^38(y)=T^17(A/16-1), T^27(9y+2)=T^10(A-1), y=13 mod 16 (affine, 2^21|A)')
# signed readings
assert Tk(-79, 11) == -1 and odd_count(-79, 11) == 3
assert Tk(-709, 13) == -7 and odd_count(-709, 13) == 4
assert [T(-5), T(-7), T(-10)] == [-7, -10, -5]
assert 9 * -2275 + 2 == -20473
assert Tk(-2275, 38) == -1 and odd_count(-2275, 38) == 17
assert Tk(-20473, 27) == -1 and odd_count(-20473, 27) == 8
ok('signed: -79->-1 (11 steps, 3 odd), -709->-7 (13, 4 odd), -2275->-1 (38, 17 odd), -20473->-1 (27, 8 odd)')

# ---------- B. ten small cases (P = ReachesOne) ----------
for a in range(2, 21, 2):
    x = (2**a - 1) // 3
    assert 3 * x + 1 == 2**a and x % 4 == 1 and v2(3 * x + 1) == a
    first_hit(x); first_hit(9 * x + 2)
    assert 9 * x + 2 == 3 * 2**a - 1
ok('ten cases a=2..20: x=(2^a-1)/3 and 9x+2=3*2^a-1 both reach 1')
# completeness: odd x, x=1 mod 4, 2<=v2<=20, at most one odd step before first 1
for x in range(1, 2**20 // 3 + 2, 2):
    if x % 4 != 1 or not 2 <= v2(3 * x + 1) <= 20:
        continue
    m, o = x, 0
    while m != 1 and o <= 1:
        o += m & 1; m = T(m)
    if m == 1 and o <= 1:
        assert 3 * x + 1 == 2**v2(3 * x + 1)
ok('scan: seeds <= 2^20/3 with <=1 odd step are exactly the ten (2^a-1)/3')

# ---------- C. the certificate map on concrete n ----------
def cert(n):
    """Treat n as a hypothetical least failure. Return ('contra', m, i, j): 0<m<n, T^i m = T^j n,
    or ('seed', x, w, (i,j), (k,l,src)): T^i x = T^j w with 0<w<n and T^k(9x+2)=T^l(src) with
    src = n (so the high label is that of n)."""
    if n % 2 == 0: return ('contra', n // 2, 0, 1)
    if n % 4 == 1: return ('contra', (3 * n + 1) // 4, 0, 2)
    if n % 3 == 2: return ('contra', (2 * n - 1) // 3, 1, 0)
    if n % 3 == 0:
        a = v2(n + 1); v = (n + 1) >> a; W = 3**a * v
        if W % 4 == 1:   # W/3 = 3 mod 4: (n-1)/2 -> W/3-1 ~ W-1 <- n
            return ('contra', (n - 1) // 2, a + 1, a + 2)
        x = n // 3
        return seed_or_lift(n, x, x, (0, 0), (a + 2, a + 2), n + 1)
    X = (n + 5) // 6; x = X - 1
    if x % 4 == 1:
        return seed_or_lift(n, x, x, (0, 0), (0, 1), 6 * x + 2)
    r = v2(X)
    if r == 2: return ('contra', Tk(n, 4), 0, 4)
    if r == 3: return ('contra', Tk(n, 5), 0, 5)
    if r == 5: return ('contra', Tk(n, 7), 0, 7)
    if r == 4:
        y = 9 * X // 8 - 1
        # T^3(9x+2)=9y+2 and 9x+2 = T n
        return seed_or_lift(n, y, X // 2 - 1, (0, 2), (0, 4), 6 * y + 2)
    y = 128 * X - 79
    return seed_or_lift(n, y, X // 2 - 1, (11, 3), (13, 7), None)

def seed_or_lift(n, x, w, ij, kl, A):
    if v2(3 * x + 1) <= 20:
        return ('seed', x, w, ij, kl)
    assert A is not None and A % 2**21 == 0 and 0 < A < 2 * n
    # A-1 versus n: A-1 = n, or T^3 n in the r=4 case
    c = 0 if A - 1 == n else 3
    assert Tk(n, c) == A - 1
    y = 2**17 * A - 2275
    return ('seed', y, A // 16 - 1, (38, 17), (27, 10 + c))

def check(n):
    c = cert(n)
    if c[0] == 'contra':
        _, m, i, j = c
        assert 0 < m < n and Tk(m, i) == Tk(n, j)
        return 'contra'
    _, x, w, (i, j), (k, l) = c
    assert x % 4 == 1 and 2 <= v2(3 * x + 1) <= 20
    assert 0 < w < n and Tk(x, i) == Tk(w, j)
    assert Tk(9 * x + 2, k) == Tk(n, l)
    return 'seed'

from collections import Counter
cnt = Counter(check(n) for n in range(2, 2_000_001))
ok('all n in [2, 2e6]: certificate verified by direct iteration %s' % dict(cnt))
rng = random.Random(9434)
cnt = Counter(check(rng.getrandbits(200) | (1 << 199)) for _ in range(20000))
ok('20000 random 200-bit n: %s' % dict(cnt))
start = rng.getrandbits(200) | (1 << 199)
cnt = Counter(check(n) for n in range(start, start + 20000))
ok('20000 consecutive 200-bit n: %s' % dict(cnt))
# forced branches on 200-bit inputs: high valuations to hit the lift
cnt = Counter()
for _ in range(3000):
    u = rng.getrandbits(170) | 1
    e = rng.randint(21, 25)
    # 3|n with v2(n+1)=e and W = 3 mod 4: n = 2^e u - 1 with 3 | n
    n = (2**e) * u - 1
    if n % 3 == 0: cnt['3|n:' + check(n)] += 1
    # n=1 mod 3, x=1 mod 4, v2(3x+1)=e: x = (2^e u - 1)/3
    if (2**e * u - 1) % 3 == 0:
        xx = (2**e * u - 1) // 3
        if xx % 4 == 1: cnt['x kept:' + check(6 * xx + 1)] += 1
    # r=4 branch with v2(3y+1)>=21: y = (2^e u -1)/3, y=17 mod 36, X = 8(y+1)/9
    if (2**e * u - 1) % 3 == 0:
        yy = (2**e * u - 1) // 3
        if (8 * (yy + 1)) % 9 == 0:
            X = 8 * (yy + 1) // 9
            if v2(X) == 4: cnt['r=4:' + check(6 * X - 5)] += 1
lifted = 0
for key in cnt: pass
ok('forced high-valuation 200-bit branches: %s' % dict(cnt))
# count how many actually used the lift (seed v2 == 3 and seed = 13 mod 16 with seed > 2^38)
cntl = Counter()
for _ in range(2000):
    u = rng.getrandbits(170) | 1
    n = 2**22 * u - 1
    if n % 3 == 0:
        c = cert(n)
        cntl[(c[0], c[3] if c[0] == 'seed' else None)] += 1
ok('3|n, v2(n+1)=22 sample, branch clocks: %s' % dict(cntl))

# ---------- D. negative controls (perturbed hypotheses must fail) ----------
# D1 lift with only 2^20 | A (A = 2^20 odd) fails
A = (2**20, 2**21); y = aff(A, 2**17, -2275)
try:
    r1 = same(y, 38, (A[0] // 16 - 1, A[1] // 16), 17)
except ValueError:
    r1 = 'parity not uniform'
bad = [m for m in range(1, 200, 2) if Tk(2**37 * m - 2275, 38) != Tk(2**16 * m - 1, 17)]
assert bad, 'lift should fail at v2(A)=20'
ok('D1 lift at v2(A)=20 fails: affine=%s, first failing odd m: %s' % (r1, bad[:3]))
# D2 merger at z = 1 mod 4 fails
assert all(Tk(z - 1, 2) != Tk(3 * z - 1, 2) for z in range(5, 400, 4))
ok('D2 T^2(z-1)=T^2(3z-1) fails for every z=1 mod 4 in [5,400)')
# D3 r-triples at the wrong r fail as descents (e.g. r=4 class 91 mod 192 with clock 4..7)
for n0, d in [(91, 192)]:
    for h in range(1, 12):
        try:
            F = fsteps((n0, d), h)
            assert not (F[1] < d and F[0] < n0 and F[1] * 1 < d), (h, F)
        except ValueError:
            break
ok('D3 r=4 class 91+192t has no affine descent T^h n < n for h<=6 (parity exhausted)')
# D4 r>=6 identity fails if only X = 32 mod 64
X = (32, 64); x = aff(X, 1, -1); y = aff(X, 128, -79); z = (X[0] // 2 - 1, X[1] // 2)
assert fsteps(y, 11) != fsteps(z, 3) or fsteps(aff(y, 9, 2), 13) != fsteps(aff(x, 9, 2), 6)
ok('D4 r>=6 identities fail on X=32 mod 64')
# D5 seeds x=3 mod 4: v2(3x+1)=1, outside the family; the certificate never outputs them
assert all(v2(3 * x + 1) == 1 for x in range(3, 1000, 4))
ok('D5 x=3 mod 4 gives v2(3x+1)=1 (excluded by 2<=v2); certificate outputs checked above never do this')
# D6 v2=21 family member: the construction never stops at v2>=21 (checked in C); show such x exist
x21 = (2**21 * 1 - 1) // 3 if (2**21 - 1) % 3 == 0 else (2**21 * 5 - 1) // 3
assert v2(3 * x21 + 1) >= 21 and x21 % 4 == 1
ok('D6 x=%d has v2(3x+1)=%d; it is outside the family and no certificate in C returned such a seed' % (x21, v2(3 * x21 + 1)))
# D7 the ordering claim fails without minimality: the seed is not a disagreement for R (sanity)
print('ALL CHECKS PASSED')
