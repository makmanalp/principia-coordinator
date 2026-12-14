"""Keep and Shield catalogues, copied from Dingus80's kolpakov-b16/licence.py (same regexes, same file-to-predicate map,
same supersets: congruence only, natural starts and side conditions dropped).  New here: every test returns the exact
sub-class of the PARAMETER where it can hit (not just yes/no), so incidences can be labelled.  Pandoro93, stdlib.
KD = work/data/floor-eligibility-lean (Keep side), SD = work/neighbour-rays/lean-inputs (Shield side): the same pair
reproduces kolpakov-b16/licence.out byte for byte (control_b16_licence.out)."""
import re, os, sys
from math import gcd
from pathlib import Path
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shield-rays'))
from common import direct_images, registered, interior_books, read
KD = Path(os.path.join(HERE, '..', 'data', 'floor-eligibility-lean'))
SD = Path(os.path.join(HERE, '..', 'neighbour-rays', 'lean-inputs'))
G = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
def lists(D, glob, kind, pat):
    out = {}
    for p in sorted(D.glob(glob)):
        for k, rhs in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', p.read_text()):
            assert k not in out; out[k] = [(int(a), int(s)) for a, s in re.findall(pat, rhs)]
    return out
def meets(c0, c1, r, M):
    """{w : c0 + c1 w = r mod M} as (w0, period) or None (b16lib.meets)"""
    g = gcd(c1, M)
    if (r - c0) % g: return None
    if c1 == 0: return (0, 1) if (c0 - r) % M == 0 else None
    Mg = M // g
    return (((r - c0) // g * pow(c1 // g, -1, Mg)) % Mg if Mg > 1 else 0, Mg)
# ---------------- Keep (issuer licence) ----------------
foot = lists(KD, 'Row314FootData[0-9]*.lean', 'Gate', G)
cheap = lists(KD, 'Row314JointCheapData*.lean', 'Gate', G)
interior = lists(KD, 'Row314InteriorBooks*.lean', 'Receipt', '⟨' + G + ',')
direct = [(int(a), int(s)) for a, s in re.findall(r'\| gate\d+ \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', (KD / 'Row314DirectSupport.lean').read_text())]
FOOT = [('Foot.%s[%d]' % (k, i), f) for k, l in foot.items() for i, f in enumerate(l)]
LOW = ([('Cheap.%s[%d]' % (k, i), f) for k, l in cheap.items() for i, f in enumerate(l)] +
       [('Interior.%s[%d]' % (k, i), f) for k, l in interior.items() for i, f in enumerate(l)] +
       [('Direct[%d]' % i, f) for i, f in enumerate(direct)])
par = lambda h0, h1: (82 + 288 * h0, 288 * h1)
R127, F127 = par(127, 288), par(226, 512)
RIMG, FIMG = par(1007, 1728), par(4775, 8192)
class Cat:
    """gates grouped by modulus: hits(V0, V1) = [(name, s0, sp)] with V0 + V1 s in gate (congruence), exact"""
    def __init__(self, gates):
        self.by = {}
        for nm, (a, m) in gates: self.by.setdefault(m, []).append((a, nm))
        self.cache = {}
    def hits(self, V0, V1):
        out = []
        for m, gl in self.by.items():
            g = gcd(V1, m); key = (m, g)
            d = self.cache.get(key)
            if d is None:
                d = {}
                for a, nm in gl: d.setdefault(a % g, []).append((a, nm))
                self.cache[key] = d
            for a, nm in d.get(V0 % g, ()):
                s0, sp = meets(V0, V1, a, m); out.append((nm, s0, sp))
        return out
CFOOT, CLOW = Cat(FOOT), Cat(LOW)
def keep_classes(O0, O1):
    """superset of Keep on the owner progression O0 + O1 s: list of (branch, gate, s0, sp)"""
    out = [('Foot(b)',) + h for h in CFOOT.hits(O0, O1)] + [('LowDonors(b)',) + h for h in CLOW.hits(O0, O1)]
    for tag, ray, tgt, cats in (('ray127:Foot', R127, F127, (CFOOT,)), ('Image', RIMG, FIMG, (CFOOT, CLOW))):
        x = meets(O0, O1, ray[0], ray[1])            # s = x0 + xp k puts the owner on the ray
        if x is None: continue
        x0, xp = x
        # t(k) = (O0 + O1 (x0 + xp k) - ray0) / ray1  (affine, exact), target = tgt0 + tgt1 t(k)
        a0 = O0 + O1 * x0 - ray[0]; a1 = O1 * xp
        assert a0 % ray[1] == 0 and a1 % ray[1] == 0
        t0, t1 = a0 // ray[1], a1 // ray[1]
        if t0 < 0:   # shift k so that t >= 0 (starts are dropped anyway; keep classes exact)
            k = (-t0 + t1 - 1) // t1; t0 += t1 * k; x0 += xp * k
        V0, V1 = tgt[0] + tgt[1] * t0, tgt[1] * t1
        for c in cats:
            for nm, k0, kp in c.hits(V0, V1):
                out.append((tag, nm, (x0 + xp * k0) % (xp * kp), xp * kp))
    return out
def keep_at(O):
    """pointwise congruence superset (licence.keep_at)"""
    def m(x, cat): return [nm for nm, (a, s) in cat if (x - a) % s == 0]
    r = m(O, FOOT) + m(O, LOW)
    if (O - R127[0]) % R127[1] == 0: r += m(F127[0] + F127[1] * ((O - R127[0]) // R127[1]), FOOT)
    if (O - RIMG[0]) % RIMG[1] == 0:
        y = FIMG[0] + FIMG[1] * ((O - RIMG[0]) // RIMG[1]); r += m(y, FOOT) + m(y, LOW)
    return r
# ---------------- Shield side ----------------
D = str(SD)
sfoot = lists(SD, 'Row314FootData[0-9]*.lean', 'Gate', G); wide = lists(SD, 'Row314WideSixData.lean', 'Gate', G)
catb = re.findall(r'\| (\w+) : Book ⟨(\d+),(\d+)⟩ Row314(FootRank|WideSix)\.(\w+)', read(D, 'CarrySixCatalog'))
EDGES = [(nm, gi, (int(fa), int(fs)), g) for nm, fa, fs, kind, b in catb for gi, g in enumerate((sfoot if kind == 'FootRank' else wide)[b])]
SIXIMG = [(int(a), int(s)) for a, s in re.findall(r'\| ray\d+ \(t : ℕ\) \(six : \((\d+)\+(\d+)\*t\)%4608=946\)', read(D, 'TwoFamilyLower'))]
used = set(re.findall(r': Used (\w+)', read(D, 'TwoFamilyIndependentOneBooks'))); tickets = {}
for p in sorted(SD.glob('Row314IndependentOwnOneData[0-9]*.lean')) + sorted(SD.glob('Row314JointOwnOneData[0-9]*.lean')):
    for k, rhs in re.findall(r'def (\w+) : List (?:Row314FootOne\.)?Ticket := \[([^\n]+)', p.read_text()):
        tickets[k] = [(int(a), int(s)) for a, s in re.findall('⟨' + G + ',', rhs)]
SIXDONOR = [('SixDonor.%s[%d]' % (b, ti), r) for b in sorted(used) for ti, r in enumerate(tickets[b])]
IMG = direct_images(D); REG = registered(D); INSIDE = interior_books(D)
TRANS = [(n, gi, (x, y), (gc, gs)) for n, x, y, b in REG for gi, (gc, gs, clk, flag) in enumerate(INSIDE[b])]
CSIX = Cat([('SixImages[%d]' % i, r) for i, r in enumerate(SIXIMG)] + SIXDONOR +
           [('EdgeTarget.%s[%d]' % (n2, g2i), g2) for n2, g2i, f2, g2 in EDGES])
def cheapsix_classes(P0, P1):
    """superset of CheapSix on the parent progression P0 + P1 s (946 mod 4608 imposed for every disjunct, as in
    licence.py: SixImages and the Edge-target disjunct require it in Lean; SixDonor tickets are also tested without it)"""
    out = []
    for nm, s0, sp in CSIX.hits(P0, P1):
        if nm.startswith('SixDonor'): out.append((nm, s0, sp)); continue
        x = meets(P0 + P1 * s0, P1 * sp, 946, 4608)
        if x: out.append((nm, (s0 + sp * x[0]) % (sp * x[1]), sp * x[1]))
    return out
