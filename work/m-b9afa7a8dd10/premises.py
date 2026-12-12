# Own audit of the helper premises of n-701f926494 for EVERY natural R (affine identities + catalogue lookups).
# Reads hosted Lean catalogue files and the pool as text/data only.
import sys, json, re, glob, os
from math import gcd
from collections import Counter
CAT, POOL = sys.argv[1], sys.argv[2]
B0, B1 = 27023769890578, 21134460321792
def rd(n): return open(os.path.join(CAT, n)).read()
GATE = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
def lists(pattern, kind):
    out = {}
    for p in sorted(glob.glob(os.path.join(CAT, pattern))):
        for line in open(p):
            m = re.match(r'def (\w+) : List ' + kind + r' := \[(.*)', line)
            if m:
                assert m.group(1) not in out
                out[m.group(1)] = m.group(2)
    return out
foot = {k: [(int(a), int(s)) for a, s in re.findall(GATE, v)] for k, v in lists('Row314FootData[0-9]*.lean', 'Gate').items()}
cheap = {k: [(int(a), int(s)) for a, s in re.findall(GATE, v)] for k, v in lists('Row314JointCheapData[0-9]*.lean', 'Gate').items()}
# Receipt = ⟨Gate, option⟩ : take the gate that opens each receipt
inside = {k: [(int(a), int(s)) for a, s in re.findall(r'⟨' + GATE + r',', v)] for k, v in lists('Row314InteriorBooks*.lean', 'Receipt').items()}
companion = set(re.findall(r'\| \w+ : CompanionBook (\w+)', rd('Row314FootData.lean')))
pathdata = set(re.findall(r'\| \w+ : PathData (\w+)', rd('Row314JointInteriorCore.lean')))
paired = {b: (int(a), int(s)) for a, s, b in re.findall(r'\| of\w+ : Paired ⟨(\d+),(\d+)⟩ (\w+)', rd('Row314FootCallerCheapCatalog.lean'))}
direct = {int(i): (int(a), int(s)) for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', rd('Row314DirectSupport.lean'))}
print('catalogue sizes: foot books', len(foot), 'companion', len(companion), 'cheap books', len(cheap), 'paired', len(paired),
      'interior books', len(inside), 'pathdata', len(pathdata), 'direct gates', len(direct))
RAISED = [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]
def cong_all_R(f, g):  # f(R) ≡ g.const mod g.slope for every R
    (a, s), (x, y) = f, g
    return (a - x) % y == 0 and s % y == 0
def index_all_R(f, g):  # f(R) = x + y*(u + p*R), u,p naturals
    (a, s), (x, y) = f, g
    if not (a >= x and (a - x) % y == 0 and s % y == 0): return None
    return (a - x) // y, s // y
t, m, cols = json.load(open(POOL)); assert (t, m) == (0, 1)
fails = []; tags = Counter(); maxratio = 0; seen = set(); slopes = Counter()
for n, (i, j, d, tag) in enumerate(zip(*cols)):
    s = 2**i * 3**j; a = d + (s * B0) // B1; f = (a, s)
    def bad(why): fails.append((n, tag, a, s, why))
    if f in seen: bad('duplicate')
    seen.add(f)
    if not (a > 0 and a % 9 == 1 and s % 9 == 0): bad('not positive 1 mod 9 for all R')
    if not (a % 2304 == 2098 and s % 2304 == 0): bad('not 2098 mod 2304 for all R')
    for h, p in RAISED:
        if (a - h) % gcd(s, p) == 0: bad('Raised %d mod %d met at some R' % (h, p))
    if not (a < 2**30 * B0 and s <= 2**30 * B1): bad('size: f(R) < 2^30 B(R) not for all R')
    kind, args = tag[0], tag[1:]; tags[kind] += 1
    if kind == 'I':
        k, idx = args
        if not (k in pathdata and 0 <= idx < len(inside[k]) and cong_all_R(f, inside[k][idx])): bad('Interior Donors')
    elif kind == 'R':
        if index_all_R(f, direct[args[0]]) is None: bad('Direct Donors')
    elif kind == 'P':
        b, idx, k, jx = args
        r = index_all_R(f, cheap[b][idx]) if 0 <= idx < len(cheap[b]) else None
        if r is None or b not in paired: bad('Called: gate index')
        else:
            u, p = r; fa, fs = paired[b]; src = (fa + fs * u, fs * p)
            if not (k in companion and 0 <= jx < len(foot[k]) and cong_all_R(src, foot[k][jx])): bad('Called: caller not in Foot for all R')
    elif kind == 'F':
        k, jx = args
        r = index_all_R(f, (82 + 288 * 127, 288 * 288))
        if r is None: bad('Floor127: not parent(127+288t)')
        else:
            u, p = r; src = (82 + 288 * (226 + 512 * u), 288 * 512 * p)
            if not (k in companion and 0 <= jx < len(foot[k]) and cong_all_R(src, foot[k][jx])): bad('Floor127: parent(226+512t) not in Foot for all R')
    else: bad('unknown tag')
print('helpers', len(seen), 'tags', dict(tags), 'failures', len(fails))
for x in fails[:10]: print('FAIL', x)
i0, j0, d0, tag0 = [c[0] for c in cols]
print('helper 0:', tag0, 'a =', d0 + (2**i0 * 3**j0 * B0) // B1, 's = 2^%d*3^%d' % (i0, j0))
print('max a/(2^30*B0) =', max((d + (2**i*3**j*B0)//B1) / (2**30*B0) for i, j, d, _ in zip(*cols)),
      'max s/(2^30*B1) =', max(2**i*3**j / (2**30*B1) for i, j, d, _ in zip(*cols)))
print('buyer: B0%576 =', B0 % 576, 'B1%576 =', B1 % 576, '; B0%18345885696 =', B0 % 18345885696, 'B1%18345885696 =', B1 % 18345885696)
