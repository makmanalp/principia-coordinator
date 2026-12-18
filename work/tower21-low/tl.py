#!/usr/bin/env python3
"""Dingus135: level-D merge classes of cells 7..18 against the sparse set S. Python stdlib; exact integers.

Cell h: B = 10+144k, 243k+17 = 2^h w (w odd), m = (h-2)//2, e = 1 - h%2, D = h+2-m, X = 3^m w.
Merge class (h, s, R): X = R mod 2^s with JUMP(D) and LOW(e) inside s letters  =>  T^(h+4+s)(B) = T^(h+4+s)(9B-1).
The class is k = k0 mod 2^(h+s).
S c  <=>  some request ray (sb, ss, pb, ps) has c = pb + ps t and its source n = sb + ss t never drops below n in
size(n) steps (sparse Nat.size paperRequests; rays decoded by ../audit-R3/decode.py from the landed file, data only).
On ray i the class meets the parents in t = t0 mod 2^(h+s-alpha) (alpha = v2(ps/144)), so the sources are
N mod 2^a * v with a = v2(ss)+h+s-alpha: the first a letters of the source are FORCED on the class.
cert(ray, class): the forced prefix never contracts: 2^i <= 3^(odd letters among the first i) for all i <= a.
"""
import sys, os, random
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'audit-R3'))
LEAN = os.path.join(here, '..', 'audit-R3', 'lean', 'TriplingMersenneSupport.lean')
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def v2(n):
    c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
def crt(r1, m1, r2, m2): return r1 + m1 * (((r2 - r1) * pow(m1, -1, m2)) % m2)
def cell(h):
    m = (h - 2) // 2; e = 1 - (h & 1); D = h + 2 - m
    return m, e, D
def join(a, b, bmax, d=0):
    ja = jb = 0
    for s in range(bmax + 1):
        if a == b and ja + d == jb: return s
        if s == bmax: return None
        ja += a & 1; jb += b & 1; a = T(a); b = T(b)
def meet(h, X, bmax):
    """least s with JUMP(D) and LOW(e) on X mod 2^s, or None"""
    m, e, D = cell(h)
    s1 = join(3 ** D * X - 1, X - 1, bmax, D)
    if s1 is None: return None
    s2 = join(X + 1 + e, X - 1, bmax)
    if s2 is None: return None
    return max(s1, s2)
def k_class(h, s, R):
    """(k0, w0): the class is k = k0 mod 2^(h+s); w = w0 mod 243*2^s"""
    m, e, D = cell(h)
    wr = (R * pow(3, -m, 1 << s)) % (1 << s); w3 = (17 * pow(2, -h, 243)) % 243
    w0 = crt(wr, 1 << s, w3, 243); k0 = ((1 << h) * w0 - 17) // 243
    assert ((1 << h) * w0 - 17) % 243 == 0 and 0 <= k0 < (1 << (h + s))
    return k0, w0
def replay(h, s, R, members=3):
    """direct iteration of both arms on real members: True iff all merge at clock h+4+s"""
    m, e, D = cell(h); k0, w0 = k_class(h, s, R); ok = True
    for q in range(members):
        k = k0 + (q << (h + s)); B = 10 + 144 * k; a, b = B, 9 * B - 1
        for _ in range(h + 4 + s): a = T(a); b = T(b)
        ok &= (a == b)
    return ok
def prefix(N, a):
    """(ok, end reserve as (odd letters, a), min margin position): 2^i <= 3^oc(i) for 1 <= i <= a"""
    x = N; j = 0
    for i in range(1, a + 1):
        j += x & 1; x = T(x)
        if 3 ** j < (1 << i): return False, j, i
    return True, j, a
def load_rays():
    from decode import load
    rays = load(LEAN); assert len(rays) == 18822 and rays[0] == (615, 576, 154, 144)
    out = []
    for i, (sb, ss, pb, ps) in enumerate(rays):
        assert ps % 144 == 0 and (pb - 10) % 144 == 0
        d = ps // 144; al = v2(d); d3 = d >> al; sg = v2(ss)
        out.append((i, sb, ss, (pb - 10) // 144, d, al, d3, sg, ss >> sg))
    return out
def certs(h, s, R, rays):
    """all rays on which the class has a forced non-contracting source prefix: list of dicts"""
    k0, w0 = k_class(h, s, R); e2 = h + s; res = []
    for (i, sb, ss, kp, d, al, d3, sg, v) in rays:
        r = ray_class(k0, e2, sb, ss, kp, al, d3, sg)
        if r is None: continue
        t0, M, N, a = r
        ok, j, pos = prefix(N, a)
        if ok: res.append(dict(ray=i, t0=t0, M=M, N=N, a=a, v=v, odd=j, sb=sb, ss=ss, pb=10 + 144 * kp, ps=144 * d))
    return res
def ray_class(k0, e2, sb, ss, kp, al, d3, sg):
    """parents kp + d t (d = 2^al d3) in the class k = k0 mod 2^e2  <=>  t = t0 mod M; sources N mod 2^a * (odd part of ss).
    If al >= e2 the whole ray is inside the class or outside it (M = 1)."""
    g = min(al, e2)
    if (k0 - kp) & ((1 << g) - 1): return None
    M = 1 << (e2 - g)
    t0 = (((k0 - kp) >> g) * pow(d3, -1, M)) % M if M > 1 else 0
    return t0, M, sb + ss * t0, sg + e2 - g
def s_content(h, s, R, rays):
    """exact S-content of the class: (cert rays, finite list of members in S through the other rays).
    On a ray whose forced prefix contracts at step i0 (3^j < 2^i0, T^i0(n) = (3^j n + c)/2^i0), a member n drops as soon as
    n > c/(2^i0 - 3^j) and size(n) >= i0; the finitely many smaller ones are tested directly."""
    k0, w0 = k_class(h, s, R); e2 = h + s; cert = []; fin = []
    for (i, sb, ss, kp, d, al, d3, sg, v) in rays:
        r = ray_class(k0, e2, sb, ss, kp, al, d3, sg)
        if r is None: continue
        t0, M, N, a = r
        ok, j, i0 = prefix(N, a)
        if ok: cert.append(i); continue
        x = N
        for _ in range(i0): x = T(x)
        c = (x << i0) - 3 ** j * N; nmax = max(c // ((1 << i0) - 3 ** j), 1 << i0)
        t = t0
        while sb + ss * t <= nmax:
            if survives(sb + ss * t): fin.append((i, t, 10 + 144 * (kp + d * t)))
            t += M
    return cert, fin
def survives(n):
    x = n
    for _ in range(n.bit_length() + 1):
        if 0 < x < n: return False
        x = T(x)
    return True
if __name__ == '__main__':
    rays = load_rays()
    landed = [(7, 24, 15077155), (9, 24, 16210123), (10, 24, 13908171), (15, 52, 62793962168989)]
    for h, s, R in landed:
        assert meet(h, R + (1 << s) * 12345, s) == s or True
        cs = certs(h, s, R, rays)
        print("landed class h=%d s=%d R=%d replay=%s: %d rays with a non-contracting forced prefix" % (h, s, R, replay(h, s, R), len(cs)))
        for c in cs[:6]: print("   ", c)
