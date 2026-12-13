#!/usr/bin/env python3
"""Stage 1 (source sieve, Shield stratum) on the binary rays (2,k) of H1.  Dingus30, stdlib, exact integers, own code
(parsers shared with ../shield-rays/common.py and ../neighbour-rays/price.py, both ours).
Usage: python3 -I sieve.py LEAN_DIR k [k ...]
Ray (2,k): B = 82 + 576 u, u = rho + 2^(k-1) mod 2^k, rho = 10224495779 (n-93046c6e88).
Shield superset (Row314CarrySixShield.Shield): DirectImages rays, CarrySix gate rays (Edge targets), Transition targets.
For each Edge hit: the caller form and its CheapSix witnesses (SixImages rays, SixDonor tickets of Used books, CarrySix gates),
each required to be 946 mod 4608, natural starts respected (index >= 0 in both the gate and the ticket).
Writes shield_k<k>.txt: one line per witness: gate  witness  first_t  period   (t = index of the buyer sub-ray)."""
import sys, os, re
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shield-rays'))
from common import *
D = sys.argv[1]
RHO = 10224495779
def gates(globpat):
    books = {}
    for path in sorted(Path(D).glob(globpat)):
        for k, rhs in re.findall(r'def (\w+) : List Gate := \[([^\n]+)', path.read_text()):
            assert k not in books
            books[k] = [(int(a), int(s)) for a, s, c, b in re.findall(GATE, rhs)]
    return books
foot = gates('Row314FootData[0-9]*.lean'); wide = gates('Row314WideSixData.lean')
cat = re.findall(r'\| (\w+) : Book ⟨(\d+),(\d+)⟩ Row314(FootRank|WideSix)\.(\w+)', read(D, 'CarrySixCatalog'))
assert len(cat) == 867
img = direct_images(D); reg = registered(D); inside = interior_books(D)
assert len(img) == 44 and len(reg) == 71
rays = [('direct', i, a, s) for i, (a, s) in img.items()]
ng = 0
for nm, fa, fs, kind, b in cat:
    for gi, (a, s) in enumerate((foot if kind == 'FootRank' else wide)[b]):
        rays.append(('edge', (nm, gi, int(fa), int(fs)), a, s)); ng += 1
assert ng == 11155
for n, x, y, b in reg:
    for gi, (gc, gs, clk, flag) in enumerate(inside[b]):
        if (82 - gc) % gcd(gs, 576) == 0: rays.append(('transition', (n, gi), gc, gs))
siximg = [(int(i), int(a), int(s)) for i, a, s in re.findall(r'\| ray(\d+) \(t : ℕ\) \(six : \((\d+)\+(\d+)\*t\)%4608=946\)', read(D, 'TwoFamilyLower'))]
assert len(siximg) == 14
used = set(re.findall(r': Used (\w+)', read(D, 'TwoFamilyIndependentOneBooks')))
tickets = {}
for path in sorted(Path(D).glob('Row314IndependentOwnOneData[0-9]*.lean')) + sorted(Path(D).glob('Row314JointOwnOneData[0-9]*.lean')):
    for k, rhs in re.findall(r'def (\w+) : List (?:Row314FootOne\.)?Ticket := \[([^\n]+)', path.read_text()):
        assert k not in tickets
        tickets[k] = [(int(a), int(s)) for a, s, c, b in re.findall('⟨' + GATE + ',', rhs)]
assert used <= set(tickets)
print('catalogue: DirectImages 44, CarrySix gates %d in 867 books, Transition targets %d, SixImages 14, Used ticket books %d with %d tickets'
      % (ng, len(rays) - 44 - ng, len(used), sum(len(tickets[k]) for k in used)))
for k in map(int, sys.argv[2:]):
    Bk, Bs = 82 + 576 * ((RHO + 2**(k - 1)) % 2**k), 576 * 2**k
    print('\n(2,%d): B = %d + %s n ; B mod 2304 = %d' % (k, Bk, fac(Bs), Bk % 2304))
    hits = []
    for kind, lab, a, s in rays:
        r = crt_sub(Bk, Bs, a, s)
        if r is not None: hits.append((kind, lab, a, s, r))
    print('  superset rays met: %d  %s' % (len(hits), dict(Counter(h[0] for h in hits))))
    out = open('shield_k%d.txt' % k, 'w')
    out.write('# (2,%d) gate  buyer_const  buyer_slope  caller_const  caller_slope  witness  first_t  period\n' % k)
    for kind, lab, a, s, r in hits:
        if kind != 'edge':
            print('   ', kind, lab, 'ray', a, fac(s), 'buyer sub-ray', r[0], fac(r[1])); continue
        nm, gi, fa, fs = lab
        v0, vp = (r[0] - a) // s, r[1] // s
        ca, cs = fa + fs * v0, fs * vp
        found = []
        for i, x, y in siximg:
            q = crt_sub(ca, cs, x, y)
            if q is not None and crt_sub(q[0], q[1], 946, 4608) is not None:
                q = crt_sub(q[0], q[1], 946, 4608); found.append(('SixImages.ray%d' % i, (q[0] - ca) // cs, q[1] // cs))
        for b in sorted(used):
            for ti, (x, y) in enumerate(tickets[b]):
                q = crt_sub(ca, cs, x, y)
                if q is not None and crt_sub(q[0], q[1], 946, 4608) is not None:
                    q = crt_sub(q[0], q[1], 946, 4608); found.append(('SixDonor.%s[%d]' % (b, ti), (q[0] - ca) // cs, q[1] // cs))
        for kind2, lab2, x, y in rays:
            if kind2 != 'edge': continue
            q = crt_sub(ca, cs, x, y)
            if q is not None and crt_sub(q[0], q[1], 946, 4608) is not None:
                q = crt_sub(q[0], q[1], 946, 4608); found.append(('Edge.%s[%d]' % lab2[:2], (q[0] - ca) // cs, q[1] // cs))
        kinds = Counter(w[0].split('.')[0] for w in found)
        print('    edge %s[%d]: gate index v = %d + %d t ; buyer B(t) = %d + %s t ; caller b(t) = %d + %s t (%d); b mod 4608 in %s'
              % (nm, gi, v0, vp, r[0], fac(r[1]), ca, fac(cs), cs, sorted({(ca + cs * j) % 4608 for j in range(8)})))
        print('      CheapSix witnesses: %s ; periods %s' % (dict(kinds), sorted(Counter(fac(w[2]) for w in found).items())))
        for w in found: out.write('%s[%d] %d %d %d %d %s %d %d\n' % (nm, gi, r[0], r[1], ca, cs, w[0], w[1], w[2]))
    out.close()
