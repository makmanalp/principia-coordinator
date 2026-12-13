#!/usr/bin/env python3
"""Plain-integer replay of the leaves of tree.py.  Dingus30, stdlib, exact.  Independent of the affine vertex model:
it walks actual orbits of actual integers with T(x) = x/2 or (3x+1)/2.
Usage: python3 -I verify.py NAME Bc Bs [--sub r m] [--n samples] [--cert]
 merged leaf (r, d): for s = 0 and random s, t = r + 2^d s: T^j(B) = T^j(9B-1) with j = v2(Bs) + d (Bs after --sub).
 helper leaf: f = const + slope s: f > 0, f = 1 mod 9, f = 2098 mod 2304, not Raised, f < 2^30 B, f in its ticket class
   (Interior: f = x mod y; Direct: f = x + y u, u >= 0), and Meets(B, f) & Meets(9B-1, 9f-1) (type S) or
   Meets(B, 9f-1) & Meets(9B-1, f) (type X), found by walking both orbits at most 400 steps.
 --cert prints for each helper leaf the affine identities with clocks (Lean-ready)."""
import sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ray29'))
import engine
def opt(name, n, default=None):
    if name in sys.argv:
        i = sys.argv.index(name); return sys.argv[i + 1:i + 1 + n]
    return default
NAME, Bc, Bs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
sub = opt('--sub', 2); NS = int(opt('--n', 1, ['3'])[0]); CERT = '--cert' in sys.argv
if sub: Bc, Bs = Bc + Bs * int(sub[0]), Bs * int(sub[1])
V2 = engine.val(Bs, 2)
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def raised(b): return b % 2304 == 1522 or b % 4608 == 370 or b % 9216 == 2674 or b % 9437184 == 6010930
def meets(x, y, n=400):
    sx = {}; a = x
    for i in range(n): sx.setdefault(a, i); a = T(a)
    a = y
    for j in range(n):
        if a in sx: return sx[a], j
        a = T(a)
    return None
def traj(c, d):
    out = [(c, d)]
    while d % 2 == 0:
        c, d = ((3 * c + 1) // 2, 3 * d // 2) if c % 2 else (c // 2, d // 2)
        out.append((c, d))
    return out
def ameet(x, y):
    tx, ty = traj(*x), traj(*y); pos = {v: i for i, v in enumerate(tx)}
    for j, v in enumerate(ty):
        if v in pos: return pos[v], j, v
    return None
rng = random.Random(2016); ok = bad = 0; jmax = 0
for l in open(NAME + '.classes.tsv'):
    if l.startswith('#'): continue
    w = l.split('\t')
    if w[4].strip() != 'merged': continue
    d, r = int(w[1]), int(w[2]); j = V2 + d
    for s in [0] + [rng.randrange(1, 2**48) for _ in range(NS - 1)]:
        x = Bc + Bs * (r + (s << d)); y = 9 * x - 1
        for _ in range(j): x, y = T(x), T(y)
        if x == y: ok += 1; jmax = max(jmax, j)
        else: bad += 1
print('%s merged leaves: integer checks ok %d, failed %d, largest clock %d' % (NAME, ok, bad, jmax))
cat = {c[1]: c for c in engine.load_catalog()}
ok = bad = 0; ratios = []
for l in open(NAME + '.helpers.tsv'):
    if l.startswith('#'): continue
    w = l.split('\t'); r, d, typ, fc, fe, nm = int(w[0]), int(w[1]), w[2], int(w[3]), int(w[4]), w[5]
    kind, name, x, y = cat[nm]
    good = True
    for s in [0] + [rng.randrange(1, 2**48) for _ in range(NS - 1)]:
        B = Bc + Bs * (r + (s << d)); f = fc + fe * s
        prem = f > 0 and f % 9 == 1 and f % 2304 == 2098 and not raised(f) and f < 2**30 * B and (f - x) % y == 0 and (kind != 'R' or f >= x)
        if typ == 'S': m1, m2 = meets(B, f), meets(9 * B - 1, 9 * f - 1)
        else: m1, m2 = meets(B, 9 * f - 1), meets(9 * B - 1, f)
        if not (prem and m1 and m2): good = False
    # form-level premises valid for all s >= 0
    from math import gcd
    form = fe % 2304 == 0 and fe % y == 0 and fe <= 2**30 * (Bs << d) and fc < 2**30 * (Bc + Bs * r) and \
        all((fc - h) % gcd(fe, p) != 0 for h, p in engine.RAISED)
    if good and form: ok += 1
    else: bad += 1
    ratios.append(fc / (Bc + Bs * r))
    if CERT:
        Bf = (Bc + Bs * r, Bs << d); B9 = (9 * Bf[0] - 1, 9 * Bf[1]); ff = (fc, fe); f9 = (9 * fc - 1, 9 * fe)
        pairs = [('B', Bf, 'f', ff), ('9B-1', B9, '9f-1', f9)] if typ == 'S' else [('B', Bf, '9f-1', f9), ('9B-1', B9, 'f', ff)]
        print('class t = %d + 2^%d s: B(s) = %d + %d s ; helper f(s) = %d + %d s ; ticket %s (%s, class %d mod %d) ; type %s' % (r, d, Bf[0], Bf[1], fc, fe, nm, kind, x, y, typ))
        for nx, xx, ny, yy in pairs:
            m = ameet(xx, yy)
            print('   T^%d(%s) = T^%d(%s) = %d + %d s' % (m[0], nx, m[1], ny, m[2][0], m[2][1]) if m else '   NO AFFINE MEETING')
print('%s helper leaves: ok %d, failed %d%s' % (NAME, ok, bad, '' if not ratios else '; f/B at s = 0 from %.3g to %.3g' % (min(ratios), max(ratios))))
