#!/usr/bin/env python3
"""Keep on the seven selected owner progressions of row (2,16).  Dingus73, stdlib, exact integers.
Landed definitions (Row314TwoFamilyIndependentPointed.Keep = Row314StratifiedPrice.Keep LowDonors (fun _ => False);
protected_five_iff: Keep b <-> Floor LowDonors b or Middle b):
  Middle b = Foot b or Image Foot b;   Floor A b = A b or (b = parent(127+288t) and Foot(parent(226+512t))) or Image A b
  Image S b = exists t, b = parent(1007+1728t) and S(parent(4775+8192t));   parent h = 82 + 288 h
  LowDonors = Called or JointInterior.Donors or DirectSupport.Donors or VirtualLocalRays.Donors
SUPERSET test (so an empty answer proves not Keep on the WHOLE progression, every w >= 0; lower cutoffs ignored):
  Foot: any gate of any Row314FootData list (not only CompanionBook lists), congruence only;
  Called and VirtualLocalRays.Donors: replaced by "meets some gate of some Row314JointCheapData list" (Called: b = value g t,
     g in a cheap list; VirtualLocalRays.donors_are_extraCheap), congruence only, the Foot(value f t) condition dropped;
  JointInterior: any receipt of any Row314InteriorBooks list (PathData not required); Direct: the 13 gates, congruence only.
Usage: python3 -I keep.py LEAN_DIR      (LEAN_DIR = work/data/floor-eligibility-lean, landed files, parsed as text)"""
import sys, re
from math import gcd
from pathlib import Path
D = Path(sys.argv[1]); GATE = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
def books(glob, kind, pat):
    out = {}
    for p in sorted(D.glob(glob + '.lean')):
        for k, rhs in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', p.read_text()):
            assert k not in out; out[k] = [(int(a), int(s)) for a, s in re.findall(pat, rhs)]
    return out
foot = books('Row314FootData[0-9]*', 'Gate', GATE)
cheap = books('Row314JointCheapData*', 'Gate', GATE)
interior = books('Row314InteriorBooks*', 'Receipt', '⟨' + GATE + ',')
direct = [(int(a), int(s)) for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', (D / 'Row314DirectSupport.lean').read_text())]
assert len(direct) == 13
CAT = {'Foot': [(k, i, a, s) for k, gl in foot.items() for i, (a, s) in enumerate(gl)],
       'Cheap': [(k, i, a, s) for k, gl in cheap.items() for i, (a, s) in enumerate(gl)],
       'Interior': [(k, i, a, s) for k, gl in interior.items() for i, (a, s) in enumerate(gl)],
       'Direct': [('direct', i, a, s) for i, (a, s) in enumerate(direct)]}
print('catalogue: Foot %d gates in %d lists, Cheap %d in %d, Interior %d in %d, Direct %d' %
      (len(CAT['Foot']), len(foot), len(CAT['Cheap']), len(cheap), len(CAT['Interior']), len(interior), len(direct)))
def meet(a, s, c, m):
    g = gcd(s, m)
    if (c - a) % g: return None
    mm = m // g
    return ((c - a) // g * pow(s // g, -1, mm)) % mm if mm > 1 else 0, mm
def hits(o, s, kinds):
    """all (kind, list, index, w0, wm): o + s w = gate (mod gate slope) on w = w0 mod wm"""
    out = []
    for kd in kinds:
        for k, i, a, y in CAT[kd]:
            q = meet(o, s, a, y)
            if q: out.append((kd, k, i) + q)
    return out
def lift(o, s, c, y, c2, y2):
    """w-classes with o + s w = c + y t for some integer t, and the image form c2 + y2 t as a form in w' (w = w0 + wm w')"""
    q = meet(o, s, c, y)
    if not q: return None
    w0, wm = q; t0 = (o + s * w0 - c) // y; t1 = s * wm // y
    assert c + y * t0 == o + s * w0 and y * t1 == s * wm
    return w0, wm, c2 + y2 * t0, y2 * t1
def keep_superset(o, s):
    res = [('direct:' + h[0],) + h[1:] for h in hits(o, s, ('Foot', 'Cheap', 'Interior', 'Direct'))]
    l = lift(o, s, 36658, 82944, 65170, 147456)                 # the 127 ray
    if l: res += [('127ray:' + h[0], h[1], h[2], l[0] + l[1] * h[3], l[1] * h[4]) for h in hits(l[2], l[3], ('Foot',))]
    l = lift(o, s, 290098, 497664, 1375282, 2359296)            # Image
    if l: res += [('image:' + h[0], h[1], h[2], l[0] + l[1] * h[3], l[1] * h[4]) for h in hits(l[2], l[3], ('Foot', 'Cheap', 'Interior', 'Direct'))]
    return res
FAM = [('control: old owner 143 family', 285522994, 286654464)] + [('selected owner, root %d' % r, o, s) for r, o, s in (
    (4244, 814664242, 2293235712), (4041, 407329597234, 1320903770112), (1495, 4400794162, 6879707136), (4683, 7428996658, 20639121408),
    (4319, 267307570, 764411904), (4575, 83596437298, 146767085568), (1050, 14219587378, 27518828544))]
for name, o, s in FAM:
    assert o % 2304 == 2098 and s % 2304 == 0
    r = keep_superset(o, s)
    print('%s: %d + %d w : Keep-superset hits %d' % (name, o, s, len(r)))
    for h in r[:12]: print('    %s %s[%d] on w = %d mod %d' % h)
