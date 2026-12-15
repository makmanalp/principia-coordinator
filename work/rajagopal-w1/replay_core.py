"""Replay of the core claims of n-534c0a3749 (Dingus86, independent code).
Sections print PASS/FAIL lines; exit code 1 if any FAIL."""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import T, tag, tag_naive, hit, v2, W1_row224

FAILS = []


def check(name, ok, extra=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' ' + str(extra) if extra != '' else ''))
    if not ok:
        FAILS.append(name)


rng = random.Random(86)

# ---- 0. tooling self-tests -------------------------------------------------
ok = True
for _ in range(300):
    h = rng.randrange(1, 700)
    z = rng.randrange(-(1 << 600), 1 << 600)
    ok &= tag(z, h) == tag_naive(z, h)
check('0a block tag == naive tag (300 random, negatives included)', ok)

# lifting identity behind "hit => actual meeting": z -> z + 2^h w adds 3^odds * w
for d in (1, -1, 5):
    ok = True
    for _ in range(200):
        h = rng.randrange(1, 200)
        z = rng.randrange(1 << 200)
        w = rng.randrange(-(1 << 80), 1 << 80)
        x, o = tag_naive(z, h, d)
        x2, o2 = tag_naive(z + (w << h), h, d)
        ok &= (o2 == o and x2 == x + 3 ** o * w)
    check('0b lifting identity in world 3x%+d' % d, ok)

# ---- 1. endpoints (MixedBundleTrajectory.endpoints, k = 73+6t) at small t ---
for t in range(0, 6):
    a = 812 + 66 * t
    n, u = 808 + 66 * t, 517 + 42 * t
    B = 2 ** a - 12
    lo = tag(B, a)[0]
    up = tag(9 * B - 1, a)[0]
    check('1 endpoints t=%d' % t, lo == 3 ** n - 1 and up == 3 ** u - 17 and 11 * (73 + 6 * t) + 9 == a
          and 11 * (73 + 6 * t) + 5 == n and 7 * (73 + 6 * t) + 6 == u)

# ---- 2. helper D(p,h) = 3^p 2^h - 44: exits, unit, price -------------------
C3 = [5, 7, 10]


def helper_checks(t, samples):
    a = 812 + 66 * t
    B = 2 ** a - 12
    wB = W1_row224(B)
    ok_all = wB == 81000 * B
    for (p, h) in samples:
        q, i = divmod(h - 22, 3)
        D = 3 ** p * 2 ** h - 44
        ok = D > 0 and D % 9 == 1 and D % 1152 == 1108 and v2((D - 20) // 4) == 4
        ok &= B % 1152 == 244 and v2((B - 20) // 4) == 3
        wD = W1_row224(D)
        ok &= wD == 81000 * D and wD < wB and 3 ** p < 2 ** (a - h)
        ok &= tag(D, h)[0] == 3 ** (h + p - 6) - 1
        ok &= tag(9 * D - 1, h)[0] == 3 ** (12 + p + 2 * q + i) - C3[i]
        ok_all &= ok
    return ok_all


for t in (0, 1, 2, 3, 7):
    a = 812 + 66 * t
    samples = []
    for _ in range(40):
        p = rng.randrange(2, 5)
        hmax = a - (4 if p == 2 else 5 if p == 3 else 7)
        samples.append((p, rng.randrange(22, hmax + 1)))
    # boundary cases
    samples += [(2, 22), (2, a - 4), (3, a - 5), (4, a - 7), (4, 22)]
    check('2a helper D(p,h): unit, row224 fee 81000, D<B, both exits; t=%d, %d samples' % (t, len(samples)),
          helper_checks(t, samples))

# residue claim for all p>=2,h>=22 symbolically by periodicity: D mod 1152 and k mod 12
ok = True
for p in range(2, 40):
    for h in range(22, 120):
        D = 3 ** p * 2 ** h - 44
        ok &= D % 1152 == 1108 and (D // 288) % 12 != 9 and (D // 288) % 4 == 3 and D % 9 == 1
check('2b D = 1108 mod 1152, index 3 mod 4 (never 9 mod 12), D = 1 mod 9 for 2<=p<40, 22<=h<120', ok)
ok = True
for t in range(0, 200):
    a = 812 + 66 * t
    Bm = (pow(2, a, 1152 * 12 * 288) - 12) % (1152 * 12 * 288)
    ok &= Bm % 1152 == 244 and (Bm // 288) % 4 == 0
check('2c B = 244 mod 1152 with index 0 mod 4 for t<200', ok)

# interval step: D(2,m+4), D(4,m+1) share the second exit; first exits 3^m-1, 3^(m-1)-1
for t in (0, 1, 2):
    a = 812 + 66 * t
    ok = True
    for m in list(range(21, 60)) + list(range(a - 40, a - 7)) + [rng.randrange(60, a - 40) for _ in range(30)]:
        D1 = 9 * 2 ** (m + 4) - 44
        D2 = 81 * 2 ** (m + 1) - 44
        e1 = tag(9 * D1 - 1, m + 4)[0]
        e2 = tag(9 * D2 - 1, m + 1)[0]
        ok &= e1 == e2 and tag(D1, m + 4)[0] == 3 ** m - 1 and tag(D2, m + 1)[0] == 3 ** (m - 1) - 1
        ok &= D1 < 2 ** a - 12 and D2 < 2 ** a - 12
    check('2d interval pair for m in [21,a-8] (ends + random), t=%d' % t, ok)
check('2e T^97(3^20-1)=1', tag(3 ** 20 - 1, 97)[0] == 1)
ok = True
for _ in range(200):
    k = rng.randrange(1 << 300)
    x = 4 * k + 3
    ok &= T(T(3 * x - 1)) == T(T(x - 1))
check('2f x=3 mod 4: 3x-1 and x-1 agree after two steps', ok)

# ---- 3. lower tails --------------------------------------------------------
LOW = {-4: (541, 16), -3: (106, 6), -2: (78, 4), -1: (1408, 4), 0: (335, 4), 1: (136, 4), 2: (774, 4), 3: (217, 4),
       4: (181, 8)}
for c, (h, j) in sorted(LOW.items()):
    n = 808 + 66 * c
    ok = hit(n, 1, j, 1, h)
    # is h the first clock at which this j meets? (information only)
    prev = hit(n, 1, j, 1, h - 1)
    check('3a lower tail c=%+d: hit(808+66c,1,%d,1,%d)' % (c, j, h), ok, '(h-1 also hits: %s)' % prev)

# sample actual grades t = 2^r + c with r >= h-3, and a random lift of the residue
RS = [0, 1, 2, 3, 5, 8, 13, 21, 34, 55, 75, 78, 103, 106, 133, 136, 178, 181, 214, 217, 255, 256, 300, 332, 335, 400,
      538, 541, 600, 771, 774, 1000, 1405, 1408, 1500, 5000]
for c, (h, j) in sorted(LOW.items()):
    good, tested = True, 0
    for r in RS:
        if r < h - 3:
            continue
        t = 2 ** r + c
        good &= hit(808 + 66 * t, 1, j, 1, h)
        tested += 1
    # arbitrary member of the progression t = c mod 2^(h-3)
    for _ in range(5):
        t = c + (rng.randrange(1, 1 << 64) << (h - 3))
        good &= hit(808 + 66 * t, 1, j, 1, h)
        tested += 1
    check('3b lower tail c=%+d holds at %d actual grades t=c mod 2^%d' % (c, tested, h - 3), good)

# the progression is sharp-ish? grades t = c + 2^(h-4) (one bit short): information only
for c, (h, j) in sorted(LOW.items()):
    t = c + (1 << (h - 4))
    print('INFO  c=%+d: same (h,j) at t=c+2^(h-4): %s' % (c, hit(808 + 66 * t, 1, j, 1, h)))

# actual-integer confirmation of the lifting at a full-size number: residue z replaced by z + 2^h*w
for c, (h, j) in sorted(LOW.items()):
    n = 808 + 66 * c
    z = pow(3, n - j, 1 << h)
    w = rng.randrange(1 << 300)
    zz = z + (w << h)
    x = tag(3 ** j * zz - 1, h)[0]
    y = tag(zz - 1, h)[0]
    check('3c c=%+d random lift of the residue meets at clock %d' % (c, h), x == y)

# ---- 4. upper --------------------------------------------------------------
ok = True
for t in [1, 3, 5, 7, 9, 255, 2 ** 100 - 1, 2 ** 300 + 3, 2 ** 759 - 3] + [2 * rng.randrange(1 << 200) + 1 for _ in range(50)]:
    ok &= hit(517 + 42 * t, 17, 1, 7, 4)
check('4a odd t: hit(u,17,1,7,4) (59 odd grades)', ok)

UP = {-4: (9, 12, -2, 10), -2: (12, 15, -6, 5), 0: (5, 8, 2, 5), 2: (9, 12, 0, 10), 4: (20, 23, -1, 1)}


def price_ok(t, j, M):
    """Is the target 3^(u-j) - M known ~1 at grade t (note's pricing conditions)?"""
    a = 812 + 66 * t
    u = 517 + 42 * t
    m = u - j
    if M == 1:
        return 20 <= m <= a - 8
    i = C3.index(M)
    p = 2 + ((m - i) % 2)
    if (m - 12 - p - i) % 2:
        return False
    q = (m - 12 - p - i) // 2
    h = 22 + 3 * q + i
    return q >= 0 and h <= a - 7 and 20 <= h + p - 6 <= a - 8 and 3 ** p < 2 ** min(a - h, 64) and 12 + p + 2 * q + i == m


for c, (rmin, h, j, M) in sorted(UP.items()):
    ok = rmin == h - 3 and hit(517 + 42 * c, 17, j, M, h)
    for r in [rmin, rmin + 1, rmin + 2, 30, 64, 100, 257, 300, 759, 1405]:
        if r < rmin:
            continue
        t = 2 ** r + c
        ok &= hit(517 + 42 * t, 17, j, M, h)
    # pricing at the least non-negative grade residue of the class and at the first actual grade
    t0 = c % (1 << (h - 3))
    ok &= price_ok(t0, j, M) and price_ok(2 ** rmin + c, j, M) and price_ok(2 ** 300 + c, j, M)
    check('4b upper tail c=%+d r>=%d: hit(u,17,%d,%d,%d) + pricing' % (c, rmin, j, M, h), ok)

# finite upper cases: even t below the tails (and r=0 with odd c)
small = set()
for c, (rmin, h, j, M) in UP.items():
    for r in range(0, rmin):
        t = 2 ** r + c
        if t >= 0 and t % 2 == 0:
            small.add(t)
for c in (-3, -1, 1, 3):
    t = 1 + c
    if t >= 0:
        small.add(t)
missing = []
rows = []
for t in sorted(small):
    u = 517 + 42 * t
    found = None
    for j in range(-19, 20):
        for M in (1, 5, 7, 10):
            if price_ok(t, j, M) and hit(u, 17, j, M, 687):
                found = (j, M)
                break
        if found:
            break
    rows.append((t, found))
    if not found:
        missing.append(t)
check('4c finite even grades (%d of them, max t=%d): some priced hit(u,17,j,M,687), |j|<=19' % (len(small), max(small)),
      not missing, 'missing=%s' % missing)
print('INFO  4c witnesses (t,(j,M)):', rows[:12], '...')
# direct actual-integer confirmation on the small ones
ok = True
for t, f in rows:
    if t > 40 or not f:
        continue
    j, M = f
    u = 517 + 42 * t
    ok &= tag(3 ** u - 17, 687)[0] == tag(3 ** (u - j) - M, 687)[0]
check('4d actual integers 3^u-17 and 3^(u-j)-M meet at clock 687 for the finite cases with t<=40', ok)

# ---- 5. world control: does the same tail test succeed in 3x-1 / 3x+5 ? ----
def hit_d(n, m, j, M, h, d):
    mod = 1 << h
    z = pow(3, n - max(0, j), mod)
    x, p = tag_naive(3 ** max(j, 0) * z - m, h, d)
    y, q = tag_naive(3 ** max(-j, 0) * z - M, h, d)
    return x == y and q == p + j


for d in (-1, 5):
    res = []
    for c, (h, j) in sorted(LOW.items()):
        # the natural world-d images of the two offsets are -d (the fixed point of T_d)
        res.append(hit_d(808 + 66 * c, d, j, d, h, d))
    print('INFO  world 3x%+d, offsets scaled by d (3^n - d vs 3^(n-j) - d), same (h,j): %s' % (d, res))
    res = [hit_d(808 + 66 * c, 1, j, 1, h, d) for c, (h, j) in sorted(LOW.items())]
    print('INFO  world 3x%+d, offsets unscaled (3^n - 1 vs 3^(n-j) - 1), same (h,j): %s' % (d, res))

print()
print('FAILS:', FAILS)
sys.exit(1 if FAILS else 0)
