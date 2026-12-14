#!/usr/bin/env python3
"""Shared helpers for the B14 / issuer 4244 replay (Dingus79, stdlib, exact integers).
Forms are pairs (a, b) meaning a + b*t, t >= 0.  T = shortcut map.  Nothing here is Lean-checked."""
import re, sys, os
from math import gcd
from pathlib import Path
S0, S1 = 833545882162, 1174136684544          # owner / source S(t)
B0, B1 = 30007651757842, 42268920643584        # buyer B(t)
def v2(n):
    k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tk(n, k):
    for _ in range(k): n = T(n)
    return n
def fwd(a, b, kmax=None):
    """forced steps of the form a + b t: returns (a', b', k, odd count, word) after k = min(v2(b), kmax) steps"""
    k = 0; o = 0; w = []
    while b % 2 == 0 and (kmax is None or k < kmax):
        if a % 2 == 0: a //= 2; b //= 2; w.append(0)
        else: a = (3 * a + 1) // 2; b = 3 * b // 2; o += 1; w.append(1)
        k += 1
    return a, b, k, o, w
def meet(a, s, c, m):
    """t-classes (t0, tm) with a + s t = c (mod m), or None"""
    g = gcd(s, m)
    if (c - a) % g: return None
    mm = m // g
    return (((c - a) // g * pow(s // g, -1, mm)) % mm if mm > 1 else 0), mm
GATE = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
def books(D, glob, kind, pat):
    out = {}
    for p in sorted(Path(D).glob(glob + '.lean')):
        for k, rhs in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', p.read_text()):
            assert k not in out; out[k] = [(int(a), int(s)) for a, s in re.findall(pat, rhs)]
    return out
def catalogue(D):
    foot = books(D, 'Row314FootData[0-9]*', 'Gate', GATE)
    cheap = books(D, 'Row314JointCheapData*', 'Gate', GATE)
    interior = books(D, 'Row314InteriorBooks*', 'Receipt', '⟨' + GATE + ',')
    direct = [(int(a), int(s)) for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', (Path(D) / 'Row314DirectSupport.lean').read_text())]
    return {'Foot': [(k, i, a, s) for k, gl in foot.items() for i, (a, s) in enumerate(gl)],
            'Cheap': [(k, i, a, s) for k, gl in cheap.items() for i, (a, s) in enumerate(gl)],
            'Interior': [(k, i, a, s) for k, gl in interior.items() for i, (a, s) in enumerate(gl)],
            'Direct': [('direct', i, a, s) for i, (a, s) in enumerate(direct)]}
def hits(CAT, o, s, kinds):
    out = []
    for kd in kinds:
        for k, i, a, y in CAT[kd]:
            q = meet(o, s, a, y)
            if q: out.append((kd, k, i) + q)
    return out
def lift(o, s, c, y, c2, y2):
    q = meet(o, s, c, y)
    if not q: return None
    w0, wm = q; t0 = (o + s * w0 - c) // y; t1 = s * wm // y
    assert c + y * t0 == o + s * w0 and y * t1 == s * wm
    return w0, wm, c2 + y2 * t0, y2 * t1
def keep_hits(CAT, o, s):
    """every catalogue hit of the form o + s w (congruence only; a SUPERSET of Keep for Cheap/Interior/Direct, exact for Foot)"""
    res = [('direct:' + h[0],) + h[1:] for h in hits(CAT, o, s, ('Foot', 'Cheap', 'Interior', 'Direct'))]
    l = lift(o, s, 36658, 82944, 65170, 147456)                 # the 127 ray: b = parent(127+288u), Foot(parent(226+512u))
    if l: res += [('127ray:' + h[0], h[1], h[2], l[0] + l[1] * h[3], l[1] * h[4]) for h in hits(CAT, l[2], l[3], ('Foot',))]
    l = lift(o, s, 290098, 497664, 1375282, 2359296)            # Image: b = parent(1007+1728u), S(parent(4775+8192u))
    if l: res += [('image:' + h[0], h[1], h[2], l[0] + l[1] * h[3], l[1] * h[4]) for h in hits(CAT, l[2], l[3], ('Foot', 'Cheap', 'Interior', 'Direct'))]
    return res
