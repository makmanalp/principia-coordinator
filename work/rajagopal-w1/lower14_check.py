"""Replay of n-3f8134c802 (14-step lower comparison + full upper receipt), Dingus100.
Stdlib, exact integers, written from the note's prose; none of the author's code was run.
Sections: tab ladder upper sha small worlds union pure.  Usage: python3 -I lower14_check.py [section ...]
Prints PASS/FAIL lines; exit code 1 on any FAIL.
"""
import hashlib, random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import tag, tag_naive, v2, W1_row224

FAILS = []
rng = random.Random(100)
M = 1 << 14
W6 = [4589, 6991, 8161, 13643, 13705, 15491]
ROWS = {4589: (23677, 3161, 3, 7), 6991: (18815, 7535, 4, 8), 8161: (26801, 398, 1, 5),
        13643: (30779, 1370, 2, 6), 13705: (26329, 1172, 2, 6), 15491: (19699, 2630, 3, 7)}
WEIGHT5 = 24583 * 2308 * 3073 * 3641 ** 2          # TriplingNineStackedThree.weight 5
COST = 2097152000 * 152 * WEIGHT5 * 196609         # EvenCoverActualParent.cost
F_NOTE = 144861005349740271207513956810752000


def check(name, ok, extra=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' ' + str(extra) if extra != '' else ''), flush=True)
    if not ok:
        FAILS.append(name)


def grade(t):
    k = 73 + 6 * t
    return k, 11 * k + 9, 11 * k + 5, 7 * k + 6, 115 + (k + 9) // 10     # k, a, n, u, L


def WB(B):
    """W1(B) for a mixed parent: HeightThreeNormalForm.price (B = 244 mod 576) = 81000 B."""
    assert B % 576 == 244
    w = W1_row224(B)
    assert w == 81000 * B
    return w


def upper_O(t, w):
    res = (pow(3, 517 - 24 * t, M) * w - 17) % M
    return tag_naive(res + M, 14)[1]


def select(t):
    """the note's rule: least 14-step upper odd count, ties by least w"""
    return min((upper_O(t, w), w) for w in W6)[::-1]


def residue(t, w=None, p3u=None):
    """r mod 9*2^L as the note constructs it (w forced if given)."""
    k, a, n, u, L = grade(t)
    if w is None:
        w, O = select(t)
    else:
        O = upper_O(t, w)
    v0 = pow(3, -66 * t, M) * w % M
    if p3u is None:
        p3u = 3 ** u
    Y, O2 = tag_naive(p3u * v0 - 17, 14)
    assert O2 == O
    m2 = 1 << (L - 14)
    j = (-Y * pow(3, -(u + O), m2)) % m2
    vL = v0 + M * j
    r = next(vL + (s << L) for s in range(9) if (vL + (s << L)) % 9 == 1)
    return r, w, O, v0


# ---------------------------------------------------------------------------
def sec_tab():
    check('tab0 cost constant: F of the note == 2097152000*152*weight5*196609', COST == F_NOTE)
    check('tab0 2187^10 < 2^111, 2*F*3^13 < 81000*2^123, F*3^20 < 81000*2^811',
          2187 ** 10 < 2 ** 111 and 2 * COST * 3 ** 13 < 81000 * 2 ** 123 and COST * 3 ** 20 < 81000 * 2 ** 811,
          'ratio %.4f' % (2 * COST * 3 ** 13 / (81000 * 2 ** 123)))
    ok = True
    first = {}
    for w in W6:
        z = pow(3, 804, M) * w % M + M
        x1, o1 = tag_naive(81 * z - 1, 14)
        x2, o2 = tag_naive(z - 1, 14)
        ok &= (z, x1, o1, o2) == ROWS[w] and x1 == x2 and o2 == o1 + 4
        # first clock at which the two affine forms (value, slope exponent) coincide
        first[w] = next(h for h in range(15) if tag_naive(81 * z - 1, h)[0] == tag_naive(z - 1, h)[0]
                        and tag_naive(z - 1, h)[1] == tag_naive(81 * z - 1, h)[1] + 4)
    check('tab1 six rows (w z x o1 o2) reproduce, o2=o1+4', ok, 'first contact clock per w: %s' % first)
    # lift: any Z = z mod 2^14, including huge and negative-shifted ones
    ok = True
    for w in W6:
        z = pow(3, 804, M) * w % M
        for _ in range(200):
            Z = z + M * rng.randrange(1 << 400)
            ok &= tag_naive(81 * Z - 1, 14)[0] == tag_naive(Z - 1, 14)[0]
    check('tab2 contact persists on 1200 random lifts Z = z + 2^14 j', ok)
    # is the six-row list exhaustive?  all residues Z mod 2^14 with a 14-step affine contact
    allz = []
    for Z in range(M):
        x1, o1 = tag_naive(81 * (Z + M) - 1, 14)
        x2, o2 = tag_naive(Z + M - 1, 14)
        if x1 == x2 and o2 == o1 + 4:
            allz.append(Z)
    allw = sorted(Z * pow(3, -804, M) % M for Z in allz)
    print('     contact residues Z mod 2^14 at clock 14: %d (odd Z: %d); the six w are %s of them'
          % (len(allz), sum(z & 1 for z in allz), 'a subset' if set(W6) <= set(allw) else 'NOT a subset'))
    print('     as w = 3^-804 Z: first 12 = %s' % allw[:12])
    byh = {}
    for h in range(1, 15):
        c = 0
        for Z in range(1 << h):
            x1, o1 = tag_naive(81 * (Z + (1 << h)) - 1, h)
            x2, o2 = tag_naive(Z + (1 << h) - 1, h)
            c += (x1 == x2 and o2 == o1 + 4)
        byh[h] = c
    print('     contact classes mod 2^h by clock h (cumulative, classes mod 2^h): %s' % byh)
    check('tab3 the six w are contact residues', set(W6) <= set(allw))


# ---------------------------------------------------------------------------
def ladder(t, v, full):
    k, a, n, u, L = grade(t)
    B = (1 << a) * v - 12
    wB = WB(B)
    ok = B % 9 == 1 and COST * (3 ** 20 * v - 1) <= wB
    ms = range(21, a - 7) if full else sorted(set([21, 22, 23, a - 10, a - 9, a - 8] +
                                                   [rng.randrange(21, a - 7) for _ in range(30)]))
    for m in ms:
        D1 = (9 << (m + 4)) * v - 44
        D2 = (81 << (m + 1)) * v - 44
        for D in (D1, D2):
            ok &= 0 < D < B and D % 9 == 1 and D % 1152 == 1108 and v2((D - 20) // 4) == 4
            wD = W1_row224(D)
            ok &= wD == 81000 * D and wD < wB
        e1 = tag(9 * D1 - 1, m + 4)[0]
        e2 = tag(9 * D2 - 1, m + 1)[0]
        ok &= e1 == e2 and tag(D1, m + 4)[0] == 3 ** m * v - 1 and tag(D2, m + 1)[0] == 3 ** (m - 1) * v - 1
    return ok, len(ms)


def sec_ladder():
    for t in (0, 1, 2):
        r = residue(t)[0]
        k, a, n, u, L = grade(t)
        for v, nm in ((r + (9 << L), 'r+9*2^L'), (1, '1'), (10, '10'), (114553 // 9 * 9 + 1, 'small')):
            ok, c = ladder(t, v, True)
            check('ladder t=%d v=%s: every m in [21,a-8] (%d pairs): helpers below B, row-224 fee 81000, '
                  'shared second exit, first exits 3^m v-1, 3^(m-1) v-1; anchor m=20 priced' % (t, nm, c), ok)
    for t in (3, 8, 20, 127):
        r = residue(t)[0]
        k, a, n, u, L = grade(t)
        ok, c = ladder(t, r + (9 << L), False)
        check('ladder t=%d v=r+9*2^L: ends + 30 random m (%d)' % (t, c), ok)
    # v not 1 mod 9: the helpers are still fine, the caller B is not a unit caller
    t = 0
    k, a, n, u, L = grade(t)
    bad = [(v, ((1 << a) * v - 12) % 9) for v in range(1, 10)]
    check('ladder role of v = 1 mod 9: B = 1 mod 9 only for v = 1 mod 9', [v for v, m in bad if m == 1] == [1], bad)


# ---------------------------------------------------------------------------
def one_case(t, v, w, O, p3n4, p3u, direct):
    """both properties at cofactor v; returns dict of booleans/values"""
    k, a, n, u, L = grade(t)
    B = (1 << a) * v - 12
    wB = WB(B)
    lo_a = 81 * p3n4 * v - 1
    up_a = p3u * v - 17
    res = {}
    if direct:
        res['endpoints'] = tag(B, a)[0] == lo_a and tag(9 * B - 1, a)[0] == up_a
    res['unit'] = B % 9 == 1 and B > 0
    res['lower'] = tag_naive(lo_a, 14)[0] == tag_naive(p3n4 * v - 1, 14)[0]
    x, o = tag(up_a, L)
    res['upper_pos'] = x > 0
    res['upper_price'] = COST * x < wB
    res['halving'] = o == O and tag_naive(up_a, 14)[1] == O
    res['horizon'] = a + L <= max(768, B.bit_length() - 1)
    res['ratio'] = COST * x / wB if x > 0 else None
    return res


def first_affordable(t, v, p3u, upto):
    k, a, n, u, L = grade(t)
    B = (1 << a) * v - 12
    wB = WB(B)
    y = p3u * v - 17
    for j in range(upto + 1):
        if y > 0 and COST * y <= wB:
            return a + j
        y = (3 * y + 1) >> 1 if y & 1 else y >> 1
    return None


def sec_upper():
    worst = 0
    TS = list(range(0, 21)) + [22, 127, 192, 513, 1322, 2047, 10007]
    for t in TS:
        k, a, n, u, L = grade(t)
        p3u = 3 ** u
        p3n4 = 3 ** (n - 4)
        r, w, O, v0 = residue(t, p3u=p3u)
        direct = t <= 2047
        ok = 0 <= r < (9 << L) and r % 9 == 1 and r % M == v0 and O <= 7
        ok &= 18 << L <= 1 << (4 * k - 2) and L + 7 <= 4 * k            # bounded box of MixedBundleHeight.limitV
        vs = [r + (9 << L)] + [r + (9 << L) * rng.randrange(1, 1 << rng.randrange(1, 300)) for _ in range(3)]
        allres = []
        for i, v in enumerate(vs):
            res = one_case(t, v, w, O, p3n4, p3u, direct and i < 2)
            allres.append(res)
            worst = max(worst, res['ratio'] or 9)
            ok &= all(val for key, val in res.items() if key != 'ratio')
        v = vs[0]
        ok &= (9 << L) <= v < (18 << L) and v <= 1 << (4 * k - 2)
        fa = first_affordable(t, v, p3u, L + 40) if t <= 513 else None
        check('upper t=%d k=%d a=%d L=%d w=%d O=%d r=%d bits: endpoints, lower contact at a+14, upper positive and '
              'priced at a+L, a+L <= log2 B, box; 4 cofactors' % (t, k, a, L, w, O, r.bit_length()), ok,
              'cost*x/W=%.3f first affordable upper clock %s (a+L=%d)' % (allres[0]['ratio'], fa, a + L))
    print('     largest cost*x/W(B) seen: %.4f' % worst)

    # ordinary lower wallet fails for these parents (MixedBundleHeight.stubborn), direct at small t
    for t in (0, 1):
        k, a, n, u, L = grade(t)
        r = residue(t)[0]
        v = r + (9 << L)
        B = (1 << a) * v - 12
        wB = WB(B)
        y, okf, mn = B, True, None
        H = max(768, B.bit_length() - 1)
        for j in range(H + 1):
            okf &= COST * y > wB
            y = (3 * y + 1) >> 1 if y & 1 else y >> 1
        check('upper t=%d: ordinary lower arm never affordable up to the horizon %d (so arm B B = false)' % (t, H), okf)

    # ---- negative controls ----
    for t in (0, 1, 5, 20):
        k, a, n, u, L = grade(t)
        p3u = 3 ** u
        p3n4 = 3 ** (n - 4)
        r, w, O, v0 = residue(t, p3u=p3u)
        v = r + (9 << L)
        B = (1 << a) * v - 12
        out = []
        # N1 flip bit 13 of the cofactor (keeps v mod 9 via +9*2^13)
        res = one_case(t, v + 9 * (1 << 13), w, O, p3n4, p3u, False)
        out.append('N1 v+9*2^13: lower %s price %s' % (res['lower'], res['upper_price']))
        n1 = (not res['lower']) and (not res['upper_price'])
        # N2 flip one bit of the upper zero run (keeps the lower class): bits 14, 20, L/2, L-20
        n2 = True
        late = []
        for bit in (14, 20, L // 2, L - 20, L - 12):
            v2_ = v + 9 * (1 << bit)
            res = one_case(t, v2_, w, O, p3n4, p3u, False)
            fa = first_affordable(t, v2_, p3u, (B.bit_length() + 8) - a)
            if bit <= L // 2:
                n2 &= res['lower'] and not res['upper_price'] and fa is None
            else:
                late.append((bit - L, res['upper_price'], None if fa is None else fa - a))
        out.append('N2 v+9*2^b, b=14,20,L/2: lower kept, upper unaffordable at every clock up to horizon+8: %s' % n2)
        out.append('N2a bits near the top (b-L, price@a+L, first affordable clock - a): %s' % late)
        res = one_case(t, v + 9 * (1 << (L - 1)), w, O, p3n4, p3u, False)
        out.append('N2b v+9*2^(L-1) (top bit): price@a+L still %s (the price has slack, see N4)' % res['upper_price'])
        # N3 (information, not a control): other labels 3^e v - 1 the lower exit meets by a+14
        lo_a = 81 * p3n4 * v - 1
        oth = [e - n for e in range(n - 12, n) if tag_naive(lo_a, 14)[0] == tag_naive(3 ** e * v - 1, 14)[0]]
        out.append('N3 lower exit also meets 3^(n+e) v-1 by a+14 for e in %s (only e <= -4 is in the paid interval)' % oth)
        n3 = -4 in oth
        # N4 clocks one earlier
        l13 = tag_naive(lo_a, 13)[0] == tag_naive(p3n4 * v - 1, 13)[0]
        x1 = tag(p3u * v - 17, L - 1)[0]
        xs = [h for h in range(L - 12, L + 1) if COST * tag(p3u * v - 17, h)[0] < 81000 * B]
        out.append('N4 lower contact already at a+13: %s; upper affordable from a+%d (L=%d)' % (l13, min(xs), L))
        # N5 random cofactor of the same size, 1 mod 9
        hits = 0
        for _ in range(50):
            vr = 9 * rng.randrange(1 << L, 2 << L) + 1
            res = one_case(t, vr, w, upper_O(t, w), p3n4, p3u, False)
            hits += bool(res['lower'] and res['upper_price'])
        out.append('N5 50 random v=1 mod 9 near 9*2^L: both properties in %d' % hits)
        # N6 v = r itself (below 9*2^L): horizon
        Br = (1 << a) * r - 12
        out.append('N6 v=r (<9*2^L): a+L <= log2 B is %s (r has %d bits, L=%d)' % (a + L <= Br.bit_length() - 1, r.bit_length(), L))
        # N7 the six w's, forced: O and price
        alt = []
        for w2 in W6:
            r2, _, O2, _ = residue(t, w2, p3u)
            res = one_case(t, r2 + (9 << L), w2, O2, p3n4, p3u, False)
            alt.append((w2, O2, res['lower'], res['upper_price'], round(res['ratio'], 3)))
        out.append('N7 each w forced (w,O,lower,price,ratio): %s' % alt)
        check('neg t=%d: N1 (bit 13) breaks both, N2 (a zero-run bit) breaks the upper only' % t, n1 and n2 and n3)
        for line in out:
            print('     ' + line)
    # horizon failure rate of v=r over t
    cnt = 0
    for t in range(0, 200):
        k, a, n, u, L = grade(t)
        r = residue(t)[0]
        cnt += not (a + L <= ((1 << a) * r - 12).bit_length() - 1)
    print('     v=r (no +9*2^L): a+L <= log2 B fails for %d of 200 grades t<200 (so "v >= 9*2^L" is not idle)' % cnt)


# ---------------------------------------------------------------------------
def sec_sha():
    rows = []
    cnt = [0] * 15
    for t in range(512):
        w, O = select(t)
        rows.append('%d %d %d\n' % (t, w, O))
        cnt[O] += 1
    h = hashlib.sha256(''.join(rows).encode()).hexdigest()
    check('sha rows "t w O", t<512', h == 'b45804e4699eff8c9654fe62bc08bee8d8c8aa9eb0ffd53fd70efaed9373b044', h[:16])
    check('sha counts of min O = 0..7 are 1 10 47 126 168 120 37 3', cnt[:8] == [1, 10, 47, 126, 168, 120, 37, 3] and sum(cnt[8:]) == 0, cnt[:9])
    ok = all(select(t) == select(t + 512) and select(t) == select(t + 512 * 77) for t in range(512))
    check('sha selection has period 512 in t (v2(3^24-1)=5: %s)' % (v2(3 ** 24 - 1) == 5), ok)
    # is the tie-break/minimum needed? worst O over the six w, per t
    mx = max(max(upper_O(t, w) for w in W6) for t in range(512))
    print('     largest O over all six w and t<512: %d (the price proof needs O <= 7; margin table in N7)' % mx)


# ---------------------------------------------------------------------------
W4 = {13643: 3, 15491: 3, 13705: 4, 4589: 5}


def sec_small():
    # upper label contact 3z-17 vs z-7 on z = 3^(u-1) v, constant in t
    ok = True
    first = {}
    for w, h in W4.items():
        for t in range(0, 2048):
            z = pow(3, 516 - 24 * t, 1 << h) * w % (1 << h) + (1 << h)
            x1, o1 = tag_naive(3 * z - 17, h)
            x2, o2 = tag_naive(z - 7, h)
            ok &= x1 == x2 and o2 == o1 + 1
        z = pow(3, 516, 32) * w % 32 + 32
        first[w] = next(h2 for h2 in range(1, 6) if tag_naive(3 * z - 17, h2)[0] == tag_naive(z - 7, h2)[0]
                        and tag_naive(z - 7, h2)[1] == tag_naive(3 * z - 17, h2)[1] + 1)
    check('small1 upper label contact (3z-17, z-7) at clocks 3,3,4,5 for w=13643,15491,13705,4589, all t<2048', ok,
          'first clocks %s' % first)
    other = {}
    for w in (6991, 8161):
        z = pow(3, 516, 1 << 14) * w % M + M
        other[w] = next((h2 for h2 in range(1, 15) if tag_naive(3 * z - 17, h2)[0] == tag_naive(z - 7, h2)[0]
                         and tag_naive(z - 7, h2)[1] == tag_naive(3 * z - 17, h2)[1] + 1), None)
    print('     the other two w at t=0: first (3z-17, z-7) contact within 14 steps: %s' % other)
    # least CRT representatives
    best = []
    for t in range(2048):
        c = []
        for w in W4:
            v0 = pow(3, -66 * t, M) * w % M
            v = next(v0 + M * s for s in range(9) if (v0 + M * s) % 9 == 1)
            c.append((v, w))
        best.append(min(c))
    mx = max(best)
    tmax = [t for t in range(2048) if best[t] == mx]
    check('small2 least cofactor over the four w: max over t<2048 is 114553 at t=1322, w=13705',
          mx == (114553, 13705) and tmax == [1322], '%s at t=%s' % (mx, tmax))
    check('small2 period: 3^66 has order 2048 mod 2^14', pow(3, 66 * 2048, M) == 1 and pow(3, 66 * 1024, M) != 1)
    ts1 = [t for t in range(2048) if pow(3, -66 * t, M) * 13705 % M == 1]
    one = [(t, w) for t in range(2048) for w in W6 if pow(3, -66 * t, M) * w % M == 1]
    check('small3 v=1 has w=13705 exactly for t = 1745 mod 2048', ts1 == [1745], 'all (t,w) with v0=1 among the six: %s' % one)
    # funding of the upper label: helper (p,h) with second exit 3^(u-1) v - 7
    ok = True
    for t in range(0, 3000):
        k, a, n, u, L = grade(t)
        p = 2 + ((u - 2) % 2)
        q, rem = divmod(u - 1 - 12 - p - 1, 2)
        h = 22 + 3 * q + 1
        ok &= rem == 0 and q >= 0 and h <= a - 7 and 20 <= h + p - 6 <= a - 8 and 3 ** p << h < 1 << a
        ok &= p == 3 and h == 773 + 63 * t
    check('small4 helper indices: p=3, h=773+63t, q>=0, h<=a-7, 20<=h+p-6<=a-8, 3^p 2^h<2^a for t<3000', ok)
    # exact-integer end to end
    for t in [0, 1, 2, 3, 5, 20, 1322, 1745]:
        k, a, n, u, L = grade(t)
        v, w = best[t]
        B = (1 << a) * v - 12
        wB = WB(B)
        lo, up = tag(B, a)[0], tag(9 * B - 1, a)[0]
        p3 = 3 ** (u - 1)
        ok = lo == 3 ** n * v - 1 and up == 3 * p3 * v - 17 and B % 9 == 1
        ok &= tag_naive(lo, 14)[0] == tag_naive(3 ** (n - 4) * v - 1, 14)[0]
        hh = W4[w]
        ok &= tag_naive(up, hh)[0] == tag_naive(p3 * v - 7, hh)[0]
        h = 773 + 63 * t
        C = (27 << h) * v - 44
        ok &= 0 < C < B and C % 9 == 1 and W1_row224(C) == 81000 * C < wB
        ok &= tag(9 * C - 1, h)[0] == p3 * v - 7 and tag(C, h)[0] == 3 ** (h - 3) * v - 1
        ok &= COST * (3 ** 20 * v - 1) <= wB
        check('small5 t=%d v=%d w=%d: endpoints, lower contact at a+14, upper label contact at a+%d, helper C=27*2^%d v-44 '
              'below B with exits 3^(u-1)v-7 and 3^%d v-1 (a-8=%d)' % (t, v, w, hh, h, h - 3, a - 8), ok)
    # negative: a cofactor in none of the four classes
    t = 0
    k, a, n, u, L = grade(t)
    bad = 0
    for _ in range(200):
        v = 9 * rng.randrange(1, 20000) + 1
        lo, up = 3 ** n * v - 1, 3 ** u * v - 17
        l = tag_naive(lo, 14)[0] == tag_naive(3 ** (n - 4) * v - 1, 14)[0]
        uu = any(tag_naive(up, hh)[0] == tag_naive(3 ** (u - 1) * v - 7, hh)[0] for hh in (3, 4, 5))
        bad += l and uu
    print('     control: 200 random v=1 mod 9 below 180000 at t=0: both short contacts in %d' % bad)


# ---------------------------------------------------------------------------
def T5(z, h):
    o = 0
    for _ in range(h):
        if z & 1:
            z = (5 * z + 1) >> 1
            o += 1
        else:
            z >>= 1
    return z, o


def fate(x, d, cap=200000):
    """cycle minimum reached by x>0 under T_d (None if cap hit)"""
    seen_small = {}
    steps = 0
    while steps < cap:
        if x < 100000:
            if x in seen_small:
                # walk the cycle
                c, y = x, x
                while True:
                    y = (3 * y + d) // 2 if y & 1 else y // 2
                    c = min(c, y)
                    if y == x:
                        return c
            seen_small[x] = 1
        x = (3 * x + d) // 2 if x & 1 else x // 2
        steps += 1
    return None


def sec_worlds():
    print('     world sweep: residues Z mod 2^14 with a 14-step affine contact of the lower pair, and')
    print('     classes mod 2^5 with a <=5-step contact of the upper label pair; literal offsets vs offsets scaled by d')
    t, v = 0, 10
    k, a, n, u, L = grade(t)
    rows = []
    for d in (1, -1, 5, -5, 7, -7, 11, -11, 13, -13):
        cnt = {}
        for name, c in (('lit', 1), ('scal', d)):
            lowc = 0
            for Z in range(M):
                x1, o1 = tag_naive(81 * (Z + M) - c, 14, d)
                x2, o2 = tag_naive(Z + M - c, 14, d)
                lowc += (x1 == x2 and o2 == o1 + 4)
            upc = 0
            for Z in range(32):
                x1, o1 = tag_naive(3 * (Z + 32) - 17 * c, 5, d)
                x2, o2 = tag_naive(Z + 32 - 7 * c, 5, d)
                upc += (x1 == x2 and o2 == o1 + 1)
            B = (1 << a) * v - 12 * c
            e = tag_naive(B, a, d)[0] == 3 ** n * v - c and tag_naive(9 * B - c, a, d)[0] == 3 ** u * v - 17 * c
            cnt[name] = (lowc, upc, e)
        rows.append((d, cnt))
        print('     3x%+d: literal (lower %d, upper %d, endpoints %s)   scaled (lower %d, upper %d, endpoints %s)'
              % (d, *cnt['lit'], *cnt['scal']))
    base = rows[0][1]['lit']
    check('worlds1 scaled offsets: same counts and endpoints in every world as in 3x+1 (world-blind half)',
          all(c['scal'] == base for d, c in rows))
    check('worlds1 literal offsets: a lower contact (gap 80) occurs only when d | 80, an upper one (gap 4) only when d | 4',
          all((c['lit'][0] == 0 or 80 % abs(d) == 0) and (c['lit'][1] == 0 or 4 % abs(d) == 0) for d, c in rows),
          [(d, c['lit'][:2]) for d, c in rows])
    # 5x+1: pairs (625Z-1, Z-1) and (5z-17, z-7)-type analogues
    lowc = 0
    for Z in range(M):
        x1, o1 = T5(625 * (Z + M) - 1, 14)
        x2, o2 = T5(Z + M - 1, 14)
        lowc += (x1 == x2 and o2 == o1 + 4)
    lowc3 = 0
    for Z in range(M):
        x1, o1 = T5(81 * (Z + M) - 1, 14)
        x2, o2 = T5(Z + M - 1, 14)
        lowc3 += (x1 == x2)
    print('     5x+1: pair (5^4 Z-1, Z-1): %d contact residues mod 2^14 (slope-matched); literal pair (81Z-1, Z-1): %d '
          '(slopes 81*5^o1 = 5^o2 impossible)' % (lowc, lowc3))
    # where the Collatz-specific input enters: small_label and the interval conclusion, reflected to 3x-1
    f1 = {}
    for m in range(20, 141):
        f1.setdefault(fate(3 ** m + 1, -1), []).append(m)
    print('     3x-1 (reflection): fates of the reflected interval labels 3^m+1, m=20..140: ' +
          ', '.join('cycle min %s: %d' % (c, len(ms)) for c, ms in sorted(f1.items(), key=lambda kv: str(kv[0]))))
    f0 = {fate(3 ** m - 1, 1) for m in range(20, 141)}
    print('     3x+1: fates of 3^m-1, m=20..140: %s' % sorted(f0))
    # a concrete reflected helper where the Below input is false in 3x-1
    wit = None
    for m in range(21, 141):
        fa_, fb = fate(3 ** m + 1, -1), fate(3 ** (m - 1) + 1, -1)
        if fa_ != fb:
            D1 = (9 << (m + 4)) + 44
            D2 = (81 << (m + 1)) + 44
            fs = [(fate(D, -1), fate(9 * D + 1, -1)) for D in (D1, D2)]
            wit = (m, fa_, fb, fs)
            break
    check('worlds2 3x-1: reflected ladder has a rung with different fates, so one reflected helper fails P(C)<->P(9C+1)',
          wit is not None and any(x != y for x, y in wit[3]), wit)
    small = sorted({fate(x, -1) for x in range(1, 2000)})
    print('     3x-1: fates of labels below 2000: %s (small_label "P n <-> P 1" is false there at n=5, 17)' % small)
    for d in (5, 7, 11, 13):
        fs = sorted({fate(x, d) for x in range(1, 3000) if x % abs(d)}, key=str)
        print('     3x%+d: fates of labels below 3000 prime to d: %s' % (d, fs))


def sec_union():
    """How rare is a lower contact?  X = 3^(n-12) v; lower exit 3^12 X - 1 against the paid labels
    3^(12-j) X - 1, j = 4..12 (synchronous affine contact by clock h, classes of X mod 2^h)."""
    for h in (14, 16, 18):
        mod = 1 << h
        tot, per = 0, {j: 0 for j in range(4, 13)}
        for X in range(mod):
            x0, o0 = tag_naive(531441 * (X + mod) - 1, h)
            hit = False
            for j in range(4, 13):
                x1, o1 = tag_naive(3 ** (12 - j) * (X + mod) - 1, h)
                if x1 == x0 and o1 == o0 + j:
                    per[j] += 1
                    hit = True
            tot += hit
        print('     clock %d: classes of the cofactor mod 2^%d with a lower contact to some paid label, gaps 4..12: %d '
              '(share %.5f); by gap %s' % (h, h, tot, tot / mod, per), flush=True)
    # the pure ray v=1: grades with a 14-step lower contact
    ts = sorted((t, w) for t in range(2048) for w in W6 if pow(3, -66 * t, M) * w % M == 1)
    ok = True
    for t, w in ts:
        k, a, n, u, L = grade(t)
        B = (1 << a) - 12
        ok &= tag(B, a + 14)[0] == tag_naive(3 ** (n - 4) - 1, 14)[0] and WB(B) == 81000 * B
    check('union pure ray v=1: 14-step lower contact exactly for (t mod 2048, w) in %s, exact at those t' % ts, ok and len(ts) == 2)


def sec_pure():
    """A second pure (v=1) progression, not in the note: t = 1260 mod 2048 has the 14-step lower contact
    (w=8161); at t=1260 the upper exit meets the fundable label 3^(u-3) - 10 at clock a+41."""
    t = 1260
    k, a, n, u, L = grade(t)
    B = (1 << a) - 12
    wB = WB(B)
    lo, up = tag(B, a)[0], tag(9 * B - 1, a)[0]
    p3 = 3 ** (u - 3)
    ok = lo == 3 ** n - 1 and up == 27 * p3 - 17 and B % 9 == 1
    ok &= tag_naive(lo, 14)[0] == tag_naive(3 ** (n - 4) - 1, 14)[0]
    x1, o1 = tag_naive(up, 41)
    x2, o2 = tag_naive(p3 - 10, 41)
    ok &= x1 == x2 and o2 == o1 + 3
    first = next(h for h in range(1, 42) if tag_naive(up, h)[0] == tag_naive(p3 - 10, h)[0])
    h = 771 + 63 * t
    C = (9 << h) - 44
    ok &= 0 < C < B and C % 9 == 1 and W1_row224(C) == 81000 * C < wB
    ok &= tag(9 * C - 1, h)[0] == p3 - 10 and tag(C, h)[0] == 3 ** (h - 4) - 1 and 20 <= h - 4 <= a - 8
    ok &= COST * (3 ** 20 - 1) <= wB
    check('pure t=1260 v=1 (a=%d): endpoints, lower contact at a+14, upper exit meets 3^(u-3)-10 at a+41 (first at %d), '
          'helper 9*2^%d-44 below B with exits 3^(u-3)-10 and 3^%d-1' % (a, first, h, h - 4), ok)
    # persistence: residue form of the upper test, and the periods
    z = pow(3, u - 3, 1 << 41) + (1 << 41)
    x1, o1 = tag_naive(27 * z - 17, 41)
    x2, o2 = tag_naive(z - 10, 41)
    per = pow(3, 42 << 38, 1 << 41) == 1 and pow(3, 42 << 37, 1 << 41) != 1 and pow(3, 66 << 38, M) == 1
    okh = all(771 + 63 * tt <= 812 + 66 * tt - 4 and 20 <= 767 + 63 * tt <= 804 + 66 * tt and (500 + 42 * tt) % 2 == 0
              for tt in range(0, 5000))
    check('pure residue form: (27z-17, z-10) meet at 41 with o2=o1+3 on z = 3^(u-3) mod 2^41; 3^42 has order 2^38 mod 2^41; '
          'helper indices p=2, h=771+63t fit for all t', x1 == x2 and o2 == o1 + 3 and per and okh)
    # how many of t < 2^38... not enumerable; report the short list of t<2048 with v=1 lower contacts
    print('     so t = 1260 mod 2^38 is a pure progression with both comparisons by a+41 (the note has t = 1745 mod 2048, by a+14)')


SECS = {'tab': sec_tab, 'ladder': sec_ladder, 'upper': sec_upper, 'sha': sec_sha, 'small': sec_small, 'worlds': sec_worlds, 'union': sec_union, 'pure': sec_pure}
if __name__ == '__main__':
    for s in (sys.argv[1:] or list(SECS)):
        print('== ' + s)
        SECS[s]()
    print('FAILS: %d %s' % (len(FAILS), FAILS))
    sys.exit(1 if FAILS else 0)
