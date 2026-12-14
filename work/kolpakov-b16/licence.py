"""Licence side for tile B16 (row (2,16)): Keep at the seven selected owners, Shield (Carry gates) on the row.
Dingus80, stdlib, exact integers.  Usage: python3 -I licence.py KEEP_LEAN_DIR SHIELD_LEAN_DIR
Lean reference (read as text): Row314TwoFamilyIndependentFootprints.protected_five_iff (Keep b <-> Floor LowDonors b or Middle b),
Row314StratifiedPrice.{Floor,Middle,Image}, Row314LocalizedFootprints.LowDonors, Row314CarrySixShield.Shield,
Row314TwoFamilyIndependentFootprints.CheapSix, Row314TwoFamilyLower.SixImages.
Both tests are SUPERSETS by congruence (natural starts and side conditions dropped), so "no hit" holds for every w >= 0.
The catalogue file formats (which file holds which list) follow our earlier readers keep.py / sieve.py; the arithmetic is new.
"""
import sys, re, json, os, random
from math import gcd
from pathlib import Path
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'shield-rays'))
from b16lib import ROW_R, ROW_M, meets
KD, SD = Path(sys.argv[1]), Path(sys.argv[2])
G = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
def lists(D, glob, kind, pat):
    out = {}
    for p in sorted(D.glob(glob)):
        for k, rhs in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', p.read_text()):
            assert k not in out; out[k] = [(int(a), int(s)) for a, s in re.findall(pat, rhs)]
    return out
def inter(p, q):
    """intersection of progressions p=(a,m), q=(b,n) as residue classes (starts ignored): (c, lcm) or None"""
    (a, m), (b, n) = p, q; g = gcd(m, n)
    if (b - a) % g: return None
    l = m // g * n
    k = ((b - a) // g * pow(m // g, -1, n // g)) % (n // g) if n // g > 1 else 0
    return ((a + m * k) % l, l)
foot = lists(KD, 'Row314FootData[0-9]*.lean', 'Gate', G)
cheap = lists(KD, 'Row314JointCheapData*.lean', 'Gate', G)
interior = lists(KD, 'Row314InteriorBooks*.lean', 'Receipt', '⟨' + G + ',')
direct = [(int(a), int(s)) for a, s in re.findall(r'\| gate\d+ \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', (KD / 'Row314DirectSupport.lean').read_text())]
FOOT = [('Foot.%s[%d]' % (k, i), f) for k, l in foot.items() for i, f in enumerate(l)]
LOW = ([('Cheap.%s[%d]' % (k, i), f) for k, l in cheap.items() for i, f in enumerate(l)] +
       [('Interior.%s[%d]' % (k, i), f) for k, l in interior.items() for i, f in enumerate(l)] +
       [('Direct[%d]' % i, f) for i, f in enumerate(direct)])
print('Keep catalogue: Foot %d gates / %d lists, Cheap %d / %d, Interior %d / %d, Direct %d' % (
    len(FOOT), len(foot), sum(map(len, cheap.values())), len(cheap), sum(map(len, interior.values())), len(interior), len(direct)))
par = lambda h0, h1: (82 + 288 * h0, 288 * h1)
R127, F127 = par(127, 288), par(226, 512)
RIMG, FIMG = par(1007, 1728), par(4775, 8192)
def shifted(P, ray, tgt):
    """P meets ray (as classes) at t = t0 mod tp  ->  the progression tgt(t) restricted to those t"""
    x = inter(P, ray)
    if x is None: return None
    t0 = ((x[0] - ray[0]) // ray[1]) % (x[1] // ray[1]); tp = x[1] // ray[1]
    return ((tgt[0] + tgt[1] * t0) % (tgt[1] * tp), tgt[1] * tp)
def keep_hits(P):
    """superset of Keep on progression P = (o0, o1): list of (branch, gate, class of P)"""
    out = []
    def scan(tag, Q, cat):
        if Q is None: return
        for nm, f in cat:
            x = inter(Q, f)
            if x: out.append((tag, nm, x))
    scan('Foot(b)', P, FOOT); scan('LowDonors(b)', P, LOW)
    scan('ray127:Foot', shifted(P, R127, F127), FOOT)
    scan('Image:Foot', shifted(P, RIMG, FIMG), FOOT); scan('Image:LowDonors', shifted(P, RIMG, FIMG), LOW)
    return out
def keep_at(O):
    """the same superset at one integer (congruence only)"""
    def m(x, cat): return [nm for nm, (a, s) in cat if (x - a) % s == 0]
    r = m(O, FOOT) + m(O, LOW)
    if (O - R127[0]) % R127[1] == 0: r += m(F127[0] + F127[1] * ((O - R127[0]) // R127[1]), FOOT)
    if (O - RIMG[0]) % RIMG[1] == 0:
        y = FIMG[0] + FIMG[1] * ((O - RIMG[0]) // RIMG[1]); r += m(y, FOOT) + m(y, LOW)
    return r
sel = json.load(open(os.path.join(HERE, 'selected.json')))
print('\n== Keep superset on the seven selected owner progressions (all w >= 0) ==')
tot = 0
for s in sel:
    h = keep_hits(tuple(s['owner'])); tot += len(h)
    print('  root %d[%d] owner %d + %d w : %d hits %s' % (s['root'][0], s['root'][1], s['owner'][0], s['owner'][1], len(h), h[:3]))
print('  total hits:', tot)
ctl = keep_hits((285522994, 286654464))
print('  control (node-143 owner 285522994 + 286654464 t, must show the two old Foot classes):', len(ctl))
for tag, nm, x in ctl: print('     ', tag, nm, 'O = %d mod %d  -> t = %d mod %d' % (x[0], x[1], ((x[0] - 285522994) // 286654464) % (x[1] // 286654464), x[1] // 286654464))

# ---------------- Shield ----------------
from common import direct_images, registered, interior_books, read
D = str(SD)
sfoot = lists(SD, 'Row314FootData[0-9]*.lean', 'Gate', G); wide = lists(SD, 'Row314WideSixData.lean', 'Gate', G)
cat = re.findall(r'\| (\w+) : Book ⟨(\d+),(\d+)⟩ Row314(FootRank|WideSix)\.(\w+)', read(D, 'CarrySixCatalog'))
edges = [(nm, gi, (int(fa), int(fs)), g) for nm, fa, fs, kind, b in cat for gi, g in enumerate((sfoot if kind == 'FootRank' else wide)[b])]
siximg = [(int(a), int(s)) for a, s in re.findall(r'\| ray\d+ \(t : ℕ\) \(six : \((\d+)\+(\d+)\*t\)%4608=946\)', read(D, 'TwoFamilyLower'))]
used = set(re.findall(r': Used (\w+)', read(D, 'TwoFamilyIndependentOneBooks'))); tickets = {}
for p in sorted(SD.glob('Row314IndependentOwnOneData[0-9]*.lean')) + sorted(SD.glob('Row314JointOwnOneData[0-9]*.lean')):
    for k, rhs in re.findall(r'def (\w+) : List (?:Row314FootOne\.)?Ticket := \[([^\n]+)', p.read_text()):
        tickets[k] = [(int(a), int(s)) for a, s in re.findall('⟨' + G + ',', rhs)]
img = direct_images(D); reg = registered(D); inside = interior_books(D)
trans = [((n, gi), (gc, gs)) for n, x, y, b in reg for gi, (gc, gs, clk, flag) in enumerate(inside[b])]
print('\n== Shield superset on the row ==')
print('catalogue: CarrySix books %d, edge gates %d, DirectImages %d, Transition targets %d, SixImages %d, SixDonor ticket books %d (%d tickets)' % (
    len(cat), len(edges), len(img), len(trans), len(siximg), len(used), sum(len(tickets[k]) for k in used)))
ROW = (ROW_R, ROW_M)
print('  DirectImages rays meeting the row:', [i for i, f in img.items() if inter(ROW, tuple(f))])
print('  Transition targets meeting the row:', [lab for lab, f in trans if inter(ROW, f)])
carry = []
for nm, gi, f, g in edges:
    x = inter(ROW, g)
    if x is None: continue
    vp = x[1] // g[1]; v0 = ((x[0] - g[0]) // g[1]) % vp            # gate index v = v0 mod vp (classes)
    P = ((f[0] + f[1] * v0), f[1] * vp)                             # parent b(v)
    Bf = (g[0] + g[1] * v0, g[1] * vp)
    wit = []
    six = inter(P, (946, 4608))
    if six:
        wit += [('SixImages', i) for i, r in enumerate(siximg) if inter(six, r)]
        wit += [('SixDonor', b, ti) for b in sorted(used) for ti, r in enumerate(tickets[b]) if inter(six, r)]
        wit += [('Edge', n2, g2i) for n2, g2i, f2, g2 in edges if inter(six, g2)]
    carry.append(dict(gate=(nm, gi), v=(v0, vp), parent=P, buyer=Bf, j=((Bf[0] - ROW_R) // ROW_M, Bf[1] // ROW_M), pmod4608=P[0] % 4608 if P[1] % 4608 == 0 else None, wit=wit))
print('  Carry gates (CarrySix Edge targets) meeting the row:', len(carry))
for c in carry:
    print('    %s[%d]: v = %d + %d s ; buyer %d + %d s (j = %d + %d s) ; parent b = %d + %d s ; b mod 4608 = %s ; CheapSix witnesses: %d %s' % (
        c['gate'][0], c['gate'][1], c['v'][0], c['v'][1], c['buyer'][0], c['buyer'][1], c['j'][0], c['j'][1], c['parent'][0], c['parent'][1], c['pmod4608'], len(c['wit']), c['wit'][:3]))

# ---------------- pointwise replay over j ----------------
from b16lib import Selector, terminals, header
S = Selector(); Tm = terminals(); H = header()
random.seed(20261214)
js = list(range(0, 2001)) + [random.randrange(10 ** e) for e in (9, 12, 15, 18, 24, 30) for _ in range(500)]
# make sure the thin source classes are exercised: add members of every source and gate class
for s in sel: js += [s['j'][0] + s['j'][1] * w for w in list(range(40)) + [random.randrange(10 ** 12) for _ in range(40)]]
for c in carry: js += [c['j'][0] + c['j'][1] * w for w in list(range(40)) + [random.randrange(10 ** 12) for _ in range(40)]]
nsrc = nkeep = ngate = nwit = 0; bad = []
for j in js:
    B = ROW_R + ROW_M * j
    assert B == 82 + 576 * (60579 + 65536 * j) and B % 576 == 82 and B % 147456 != 65170
    for s in sel:
        if (j - s['j'][0]) % s['j'][1] == 0 and j >= s['j'][0]:
            w = (j - s['j'][0]) // s['j'][1]; nsrc += 1
            t = s['t'][0] + s['t'][1] * w; O = 2098 + 2304 * t
            i, z = S.pick(t)                                   # literal locate
            (c, sl), fee = H[i]
            ok = i == s['node'] and c + sl * z == O and any(C + Sl * z == B for C, Sl, _, _ in Tm[i])
            if not ok: bad.append(('source', j, s['root']))
            k = keep_at(O)
            if k: nkeep += 1; bad.append(('KEEP', j, s['root'], k[:2]))
    for c in carry:
        if (j - c['j'][0]) % c['j'][1] == 0:
            ngate += 1; sidx = (j - c['j'][0]) // c['j'][1]; b = c['parent'][0] + c['parent'][1] * sidx
            w = [1 for r in siximg if (b - r[0]) % r[1] == 0] + [1 for k2 in used for r in tickets[k2] if (b - r[0]) % r[1] == 0] + \
                [1 for _, _, _, g2 in edges if (b - g2[0]) % g2[1] == 0]
            if b % 4608 == 946 and w: nwit += 1; bad.append(('CHEAPSIX', j, c['gate']))
print('\n== pointwise over %d values of j (0..2000, random up to 1e30, plus members of every source/gate class) ==' % len(js))
print('  (j, source) incidences %d, literal pick + Terminal membership all ok: %s ; Keep-superset hits %d' % (nsrc, not [b for b in bad if b[0] == 'source'], nkeep))
print('  (j, Carry gate) incidences %d ; CheapSix-superset hits at the parent %d' % (ngate, nwit))
print('  discrepancies:', bad[:5] if bad else 'none')
