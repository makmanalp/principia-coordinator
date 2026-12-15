#!/usr/bin/env python3
"""Exact replay and registration test of the donors printed by pairdfs / donors30.  Dingus106, stdlib, exact integers.
Usage: python3 -I replay30.py FILE... [--quiet]
Line: S|X k o e Dmod lo hi  (lo/hi = back-step parities of the arm reaching x; the donor form is rebuilt from the word alone).
Source (t = 1+2v, clock 42): x(v) = 62022513896062 + 3^29 v, z(v) = 15071470876742459 + 3^34 v = 243 x - 607,
S(v) = S0 + S1 (1+2v).  Checks per donor: (1) both contacts as affine identities in the class variable w and on random
integers; (2) residue class (five / own one / six / raised / other) and fee table of the original stock; (3) catalogue
congruences (supersets, cats.py readers of the landed Lean lists): Foot (Middle), LowDonors / 127 ray / Image (Floor),
DirectImages / CarrySix Edge targets with CheapSix parent / Transition targets (Carry = Row314CarrySixShield.Shield)."""
import sys, os, random
from math import gcd, log2
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'kolpakov-b03-05'))
S0, S1 = 104845689586796338, 129850124217090048
X0, Z0 = 55414650427241, 13465760053818349            # at clock 41, forms in t
XV, ZV = (X0 + 3**29) // 2, (Z0 + 3**34) // 2         # clock 42, forms in v
assert (XV, ZV) == (62022513896062, 15071470876742459) and ZV == 243 * XV - 607
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tk(n, k):
    for _ in range(k): n = T(n)
    return n
def fwd(a, b):
    k = 0
    while b % 2 == 0:
        if a % 2 == 0: a //= 2; b //= 2
        else: a = (3 * a + 1) // 2; b = 3 * b // 2
        k += 1
    return a, b, k
assert fwd(S0 + S1, 2 * S1) == (XV, 3**29, 42) and Tk(9 * (S0 + S1) - 1, 41) == Z0 + 3**34 + 1   # the true upper head is Z+1
def solve(a, s, r, m):
    """{v : a + s v = r mod m} as (v0, period) or None"""
    g = gcd(s, m)
    if (r - a) % g: return None
    mm = m // g
    return (((r - a) // g * pow(s // g, -1, mm)) % mm if mm > 1 else 0, mm)
def donor(o_, k, lo, hi):
    """the form D(w) on the class v = r + q w fixed by the word; returns (D0, D1, r, q) or None"""
    word = [((lo >> i) if i < 64 else (hi >> (i - 64))) & 1 for i in range(k)]      # back-steps from x
    # node = (2^k x(v) - c)/3^o : forward constant c of the word read forwards
    c = 0; o = 0
    for p in reversed(word):
        if p: c = 3 * c + 2 ** 0 * 1; c = c  # placeholder, replaced below
    # do it by exact backward steps on the form (A + B v)/3^d kept as integers A, B, d
    A, B, d = XV, 3**29, 0
    for p in word:
        if p: A, B, d = 2 * A - 3**d, 2 * B, d + 1
        else: A, B = 2 * A, 2 * B
    M = 3**d; r, q = 0, 1
    cl = solve(A, B, 0, M)
    if cl is None: return None
    r, q = cl
    n0, n1 = (A + B * r) // M, B * q // M                    # node(w) = n0 + n1 w
    tgt, mod = (1, 9) if o_ == 'S' else (8, 81)
    cl = solve(n0, n1, tgt, mod)
    if cl is None: return None
    r, q = r + q * cl[0], q * cl[1]; n0, n1 = (A + B * r) // M, B * q // M
    assert (A + B * r) % M == 0 and (B * q) % M == 0
    return ((n0, n1) if o_ == 'S' else ((n0 + 1) // 9, n1 // 9)) + (r, q)
RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))
def family(D0, D1):
    assert D0 % 288 == 82 and D1 % 288 == 0
    h0, h1 = (D0 - 82) // 288, D1 // 288
    if h1 % 32768 == 0 and h0 % 32768 == 20871: return 'raised'
    if h0 % 8 == 7 and h1 % 8 == 0: return 'five'
    if h0 % 2 == 0 and h1 % 2 == 0: return 'one'
    if h0 % 16 == 3 and h1 % 16 == 0: return 'six'
    if (h0 % 8 == 5 and h1 % 8 == 0) or (h0 % 16 == 1 and h1 % 16 == 0) or (h0 % 32 == 9 and h1 % 32 == 0): return 'raised'
    return 'other(h%%32=%d)' % (h0 % 32)
def main():
    quiet = '--quiet' in sys.argv; files = [a for a in sys.argv[1:] if not a.startswith('--')]
    import cats
    rnd = random.Random(30); seen = set(); rows = []
    for f in files:
        for l in open(f):
            p = l.split()
            if len(p) < 7 or p[0] not in 'SX': continue
            o_, k, od, e, dm, lo, hi = p[0], int(p[1]), int(p[2]), int(p[3]), int(p[4]), int(p[5]), int(p[6])
            dn = donor(o_, k, lo, hi); assert dn is not None, l
            D0, D1, r, q = dn
            if (o_, k, D0, D1) in seen: continue
            seen.add((o_, k, D0, D1))
            # (1) contacts: affine identities in w, then integers
            xs, zs = (XV + 3**29 * r, 3**29 * q), (ZV + 3**34 * r, 3**34 * q)
            lw, up = fwd(D0, D1), fwd(9 * D0 - 1, 9 * D1)
            assert lw[2] == up[2] == k, l
            assert (lw[:2], up[:2]) == ((xs, zs) if o_ == 'S' else (zs, xs)), l
            for w in [0, 1, 2] + [rnd.randrange(10**30) for _ in range(20)]:
                v = r + q * w; t = 1 + 2 * v; d = D0 + D1 * w
                a, b = Tk(d, k), Tk(9 * d - 1, k); x, z = X0 + 3**29 * t, Z0 + 3**34 * t
                assert Tk(S0 + S1 * t, 41) == x and Tk(9 * (S0 + S1 * t) - 1, 41) == z + 1
                assert (a, b) == ((x // 2, z // 2) if o_ == 'S' else (z // 2, x // 2)), l
            rows.append((k, o_, od, D0, D1, r, q))
    rows.sort()
    print('donors replayed (both contacts exact as forms and on 23 integers each): %d' % len(rows))
    Sv0, Sv1 = S0 + S1, 2 * S1
    for k, o_, od, D0, D1, r, q in rows:
        fam = family(D0, D1); s0, s1 = Sv0 + Sv1 * r, Sv1 * q          # S on the class
        ratio = max(D0 / s0, D1 / s1); lr = log2(ratio)
        fee = {'five': 'Floor 1 / Middle 2^65 / else >= 2^94', 'one': 'Carry (Shield) 2^30 / else >= 2^96', 'six': '>= 2^94', 'raised': '>= 2^640'}.get(fam, 'not an open family')
        line = '%s clocks %d/42 odd=%d  D = %d + 2^%d*3^%d w  on v = %d mod 3^%d  [%s]  D/S <= 2^%.2f  fee: %s' % (
            'straight' if o_ == 'S' else 'crossed ', k, od, D0, (D1 & -D1).bit_length() - 1, round(log2(D1 // (D1 & -D1)) / log2(3)), r, round(log2(q) / log2(3)) if q > 1 else 0, fam, lr, fee)
        out = []
        if fam == 'five':
            for h in cats.keep_classes(D0, D1):
                br, gate, w0, wp = h
                kind = 'Middle' if br == 'Foot(b)' else 'Floor'
                need = 0 if kind == 'Middle' else 65
                out.append('%s via %s %s on w = %d mod %d%s' % (kind, br, gate, w0, wp, '' if lr < need else '  [price fails on this line: needs D/S < 2^%d]' % need))
        elif fam == 'one':
            for i, fr in cats.IMG.items():
                x = cats.meets(D0, D1, fr[0], fr[1])
                if x: out.append('Carry seed via DirectImages ray %s on w = %d mod %d' % (i, x[0], x[1]))
            for nm, gi, fc, g in cats.EDGES:
                x = cats.meets(D0, D1, g[0], g[1])
                if not x: continue
                # parent b = fc0 + fc1 * tpar, tpar = (D - g0)/g1 on w = x0 + xp u
                a0 = D0 + D1 * x[0] - g[0]; a1 = D1 * x[1]; assert a0 % g[1] == 0 and a1 % g[1] == 0
                t0, t1 = a0 // g[1], a1 // g[1]
                lic = cats.cheapsix_classes(fc[0] + fc[1] * t0, fc[1] * t1)
                out.append('Carry Edge target %s[%d] on w = %d mod %d (gate parameter %d + %d u, %s); CheapSix parent classes: %s' % (
                    nm, gi, x[0], x[1], t0, t1, 'natural from u = 0' if t0 >= 0 else 'NEGATIVE start', [(n, a, b) for n, a, b in lic][:6] or 'none'))
            for n, gi, src, g in cats.TRANS:
                x = cats.meets(D0, D1, g[0], g[1])
                if x: out.append('Transition target %s[%d] on w = %d mod %d (source must be Shield)' % (n, gi, x[0], x[1]))
        if quiet and not out and fam not in ('five', 'one'): continue
        print(line)
        for s in out: print('      ' + s)
        if fam in ('five', 'one') and not out: print('      no catalogue congruence at all on this line (not Foot / LowDonors / ray / Image / Carry target)')
if __name__ == '__main__': main()
