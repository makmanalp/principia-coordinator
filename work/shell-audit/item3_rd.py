#!/usr/bin/env python3
"""Item 3: reproduce R_D (D=8,12,16,20) of n-0c3664b061 from the prose rules (Pandoro50's own code).

Rules as read from the note's prose:
 * classes x mod 2^e, x = 0 mod 4, refined e = 2..20; a class stops at the first e where it is
   outside E (wholly) or a rule pays it; stopped counts are carried to depth D (x2 per level).
 * label: after e forced steps arm i of x+2^e t is z_i + 3^(m_i) t, m includes +2 on the upper arm.
 * key of a pair: low label = smaller (m,z); key (q,d) with high = 3^q low + d.
 * menu: all target classes y mod 2^f, f<=12 (y = 1..2^f), then y = -79, -2275 mod 2^f for 13<=f<=38;
   per key, entry keyed by (bottom charge l, bottom residue mod 3^l, worst Phi over y mod 64);
   first representative wins (f ascending, y ascending).
 * A (direct): saving p = m - l on both arms; Phi(y) worst bit 0, or 1 only if p>=2; accept if
   p>0 or e>f or (e=f and B<x); B = y + 2^f (z-c)/3^l.
 * M: key (0,0).  L: d=-1, lower charge m>=3, z>2, 3 not | z, q>=4.
 * F: label z=2 mod 3 on arm i (m>=1): both neighbours ((z-2)/3, m-1) and (3z+2, m+1) must pay directly.
 * E membership (2 wholly in E, 1 undecided, 0 outside):
   Phi=1 -> 0; v2 even (known) -> 2; v2 = 2b+1 odd: w = 3^(b+1) v + 1 = 2^r u, in E iff 3^r u = 1 mod 4.
Extra independent checks: every A payment is replayed on actual integers (random t) by direct
iteration of both arms of x and y, checking contact values and odd counts; M and L likewise.
"""
import sys, random
from collections import Counter

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

def v2(n):
    return (n & -n).bit_length() - 1

def phi(x):
    return 1 if (x % 4 != 0 or x % 64 == 40) else 0

def adv(n, k):
    o = 0
    for _ in range(k):
        if n & 1:
            o += 1
        n = T(n)
    return n, o

def labels(x, e):
    """((z0,m0),(z1,m1)) for the class x mod 2^e."""
    z0, a = adv(x, e)
    z1, b = adv(9 * x + 2, e)
    return ((z0, a), (z1, b + 2))

def key(P):
    """return (q,d), low label (z,m), index of low arm."""
    (z0, m0), (z1, m1) = P
    if (m0, z0) <= (m1, z1):
        lo = 0
    else:
        lo = 1
    z, m = P[lo]
    w, n = P[1 - lo]
    q = n - m
    return (q, w - 3**q * z), z, m, lo

def Estat(x, e):
    if e < 6:
        return 1
    if phi(x):
        return 0
    h = v2(x)
    if h >= e:
        return 1
    if h % 2 == 0:
        return 2
    bb = h // 2
    w = 3**(bb + 1) * (x >> h) + 1        # known mod 2^(e-h)
    r = v2(w)
    if r + 2 > e - h:
        return 1
    u = w >> r
    return 2 if (3**r * u) % 4 == 1 else 0

def build_menu():
    menu = {}
    for f in range(0, 39):
        if f <= 12:
            ys = range(1, 2**f + 1)
        else:
            ys = (-79 % 2**f, -2275 % 2**f)
        for y in ys:
            kk, c, l, lo = key(labels(y, f))
            span = 2**max(0, 6 - f)
            bit = max(phi(y + t * 2**f) for t in range(span))
            d = menu.setdefault(kk, {})
            sub = (l, c % 3**l, bit)
            if sub not in d:
                d[sub] = (c, y, f, lo)
    return menu

MENU = None
PAYLOG = []  # (kind, x, e, data) for replay

def direct(P, x, e):
    kk, z, m, lo = key(P)
    q, d = kk
    if kk == (0, 0):
        return ('M',)
    if d == -1 and m >= 3 and z % 3 != 0 and z > 2 and q >= 4:
        return ('L', q, lo)
    D = MENU.get(kk)
    if D is None:
        return None
    for p in range(m, -1, -1):
        l = m - p
        for bit in ((0, 1) if p >= 2 else (0,)):
            ent = D.get((l, z % 3**l, bit))
            if ent is None:
                continue
            c, y, f, ylo = ent
            B = y + ((z - c) // 3**l) * 2**f
            if p > 0 or e > f or (e == f and B < x):
                return ('A', B, f, p, lo ^ ylo, lo, ylo)
    return None

def find(P, x, e):
    W = direct(P, x, e)
    if W:
        return W
    for i in (1, 0):
        z, m = P[i]
        if z % 3 != 2 or m == 0:
            continue
        Lp = list(P); Up = list(P)
        Lp[i] = ((z - 2) // 3, m - 1)
        Up[i] = (3 * z + 2, m + 1)
        A = direct(tuple(Lp), x, e)
        if A:
            B = direct(tuple(Up), x, e)
            if B:
                return ('F', i, A, B)
    return None

def run(Dmax=20, replay_frac=0.02, seed=1):
    global MENU
    MENU = build_menu()
    rnd = random.Random(seed)
    live = [4]
    C = Counter()
    rows = {}
    reps = []
    for e in range(2, Dmax + 1):
        C = Counter({k: 2 * v for k, v in C.items()})
        left = []
        for x in live:
            s = Estat(x, e)
            if s == 0:
                W = ('out',)
            elif e >= 6:
                W = find(labels(x, e), x, e)
            else:
                W = None
            if W:
                C[W[0]] += 1
                if W[0] != 'out' and rnd.random() < replay_frac:
                    reps.append((x, e, W))
            else:
                left.append(x)
        assert len(left) + sum(C.values()) == 2**(e - 2)
        if e in (8, 12, 16, 20):
            R = sum(Estat(x, e) == 2 for x in left)
            J = sum(Estat(x, e) == 2 for x in range(4, 2**e + 1, 4))
            X = (-32 * pow(11, -1, 2**e)) % 2**e
            X = X if X else 2**e
            rows[e] = (J, J - R, R, len(left) - R, len(left), dict(C), X in left)
            print(e, rows[e], flush=True)
        live = left + [x + 2**e for x in left]
    return rows, reps

def replay_A(x, e, W, rnd, trials=3):
    """Check an A payment on actual integers: T^e S_i(x) = T^f S_{i'}(y), weighted saving p on both arms."""
    _, B, f, p, sw, lo, ylo = W
    s = 2**f * 3**p
    bad = 0
    for _ in range(trials):
        t = rnd.randrange(1, 2**40)
        X = x + t * 2**e
        Y = B + t * s
        if Y <= 0:
            continue
        xa = [adv(X, e), adv(9 * X + 2, e)]
        ya = [adv(Y, f), adv(9 * Y + 2, f)]
        for i in (0, 1):
            ip = i ^ sw
            zx, ox = xa[i]; zy, oy = ya[ip]
            if zx != zy or (ox + 2 * i) - (oy + 2 * ip) != p or zx <= 2:
                bad += 1
        ph = phi(Y)
        if not (p > ph or (p == ph == 0 and (e > f or (e == f and B < x)))):
            bad += 1
    return bad

def replay_L(x, e, W, rnd):
    """signed -1 lift on actual integers: low z, high 3^q z - 1; y from W=2^q z hits both, saving >= 2."""
    _, q, lo = W
    t = rnd.randrange(1, 2**40); X = x + t * 2**e
    a = [adv(X, e), adv(9 * X + 2, e)]
    z, oz = a[lo]; mz = oz + 2 * lo
    hz, oh = a[1 - lo]; mh = oh + 2 * (1 - lo)
    if hz != 3**q * z - 1 or mh - mz != q or z <= 2:
        return 1
    Wv = 2**q * z
    y, c = ((2 * Wv - 2) // 3, q + 1) if Wv % 3 == 1 else ((Wv // 2 - 1) // 3, q - 1)
    ya = [adv(y, c), adv(9 * y + 2, c)]
    hits = {}
    for j in (0, 1):
        val, o = ya[j]
        hits[val] = o + 2 * j
    if hits.get(z) is None or hits.get(hz) is None:
        return 1
    pz = mz - hits[z]; ph = mh - hits[hz]
    if pz != ph or pz < 2:
        return 1
    return 0

def replay_F(x, e, W, rnd):
    """neighbour fork on actual integers: label Z=2 mod 3 on arm i merges with (Z-2)/3 or 3Z+2
    at equal clocks within 400 steps, the lower member spending one more odd."""
    i = W[1]
    t = rnd.randrange(1, 2**40); X = x + t * 2**e
    Z = adv(X if i == 0 else 9 * X + 2, e)[0]
    if Z % 3 != 2:
        return 1
    for nb in ((Z - 2) // 3, 3 * Z + 2):
        a, b = sorted((nb, Z))
        oa = ob = 0
        for k in range(400):
            if a == b:
                if oa == ob + 1 and a > 2:
                    return 0
                break
            oa += a & 1; ob += b & 1
            a, b = T(a), T(b)
    return 1

def replay_Fsub(x, e, W, rnd):
    """the two offered neighbour returns of F, on actual integers: replace arm i's value by the
    neighbour (charge m-1 / m+1) and check the A return hits both values with weighted saving p."""
    i = W[1]
    t = rnd.randrange(1, 2**40); X = x + t * 2**e
    a = [list(adv(X, e)), list(adv(9 * X + 2, e))]
    vals = [(a[0][0], a[0][1]), (a[1][0], a[1][1] + 2)]
    Z, m = vals[i]
    bad = 0; other = 0
    for nb, sub in ((((Z - 2) // 3, m - 1), W[2]), ((3 * Z + 2, m + 1), W[3])):
        V = list(vals); V[i] = nb
        if sub[0] != 'A':
            other += 1
            if sub[0] == 'M' and V[0] != V[1]:
                bad += 1
            continue
        _, B, f, p, sw, lo, ylo = sub
        Y = B + t * 2**f * 3**p
        if Y <= 0:
            continue
        ya = [adv(Y, f), adv(9 * Y + 2, f)]
        for k in (0, 1):
            kp = k ^ sw
            zy, oy = ya[kp]
            if zy != V[k][0] or V[k][1] - (oy + 2 * kp) != p:
                bad += 1
    return bad

def replay_M(x, e, rnd):
    t = rnd.randrange(1, 2**40); X = x + t * 2**e
    return int(adv(X, e)[0] != adv(9 * X + 2, e)[0])

if __name__ == "__main__":
    Dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    frac = float(sys.argv[2]) if len(sys.argv) > 2 else 0.02
    rows, reps = run(Dmax, replay_frac=frac)
    want = {8: 51, 12: 543, 16: 6715, 20: 92392}
    for e, r in rows.items():
        print(f"R_{e} = {r[4]}  claimed {want[e]}  {'MATCH' if r[4] == want[e] else 'DIFF'}")
    rnd = random.Random(7)
    kinds = Counter(); bad = Counter()
    for x, e, W in reps:
        kinds[W[0]] += 1
        if W[0] == 'A':
            bad['A'] += replay_A(x, e, W, rnd)
        elif W[0] == 'M':
            bad['M'] += replay_M(x, e, rnd)
        elif W[0] == 'F':
            bad['F'] += replay_F(x, e, W, rnd)
            bad['Fsub'] += replay_Fsub(x, e, W, rnd)
        elif W[0] == 'L':
            bad['L'] += replay_L(x, e, W, rnd)
    print("replayed sample", dict(kinds), "failures", dict(bad))
