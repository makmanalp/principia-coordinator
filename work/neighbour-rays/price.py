#!/usr/bin/env python3
"""(1) Price of the neighbour-ray buyers B'(n) = B0 + 2^30*3^8*e + 2^30*3^9*n, e = 1, 2.
Stdlib, exact integers.  Usage: python3 -I price.py LEAN_DIR
(a) unmarked: B' = 280260370 mod 18345885696 (the chart of RayFortyOneChart.terminals used in Ray40HelperPrice.buyer_price).
(b) Shield superset test.  Row314CarrySixShield.Shield R c needs: c in DirectImages, or c = value g.form t for a gate g of a
    Row314CarrySix.Book (Edge target), or c = Transition image of a Shield point.  We intersect the ray B' with
    every DirectImages ray, every gate ray of every CarrySix book, and every Transition target ray (all 576 receipts of the
    71 Registered books that can be 82 mod 576).  An empty intersection with all of them means: never Shield."""
import sys, os, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shield-rays'))
from common import *
D = sys.argv[1]
B0, B1 = 27023769890578, 2**30 * 3**9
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
        rays.append(('edge', (nm, gi), a, s)); ng += 1
nt = 0
for n, x, y, b in reg:
    for gi, (gc, gs, clk, flag) in enumerate(inside[b]):
        if (82 - gc) % gcd(gs, 576) == 0: rays.append(('transition', (n, gi), gc, gs)); nt += 1
print('rays in the Shield superset: direct 44, CarrySix gate occurrences %d, Transition targets %d' % (ng, nt))
for e in (0, 1, 2):
    bp = B0 + 2**30 * 3**8 * e
    u = (bp - 82) // 576
    print('e = %d: b\' = %d; b\' mod 576 = %d; b\' mod 18345885696 = %d (chart residue 280260370: %s); u mod 729 = %d'
          % (e, bp, bp % 576, bp % 18345885696, bp % 18345885696 == 280260370 and B1 % 18345885696 == 0, u % 729))
    hits = []
    for kind, lab, a, s in rays:
        r = crt_sub(bp, B1, a, s)
        if r is not None: hits.append((kind, lab, a, s, r))
    print('   rays of the superset that meet {b\' + 2^30 3^9 n}: %d' % len(hits))
    for kind, lab, a, s, r in hits[:20]:
        print('     ', kind, lab, 'ray', a, fac(s), ' meets at n0 =', (r[0] - bp) // B1, 'period', r[1] // B1)
# nearest misses: the largest gcd-modulus on which some superset ray agrees with b'
for e in (1, 2):
    bp = B0 + 2**30 * 3**8 * e; best = []
    for kind, lab, a, s in rays:
        g = gcd(s, B1); d = (bp - a) % g
        best.append((v(d, 3) if d else 99, v(g, 3), v(d, 2) if d else 99, v(g, 2), kind, lab))
    c = {}
    for v3d, v3g, v2d, v2g, kind, lab in best:
        why = '3-adic' if v3d < v3g else ''; why += '+2-adic' if v2d < v2g else ''
        c[(kind, why)] = c.get((kind, why), 0) + 1
    print('e = %d: obstruction prime per superset ray:' % e, sorted(c.items()))

# ---- (c) exact Shield test on the three rays: the only Edge into B' is gate 16 of b6561_3297 -------------------------
print('\n(c) exact Shield membership')
six = {nm: (int(a), int(s)) for nm, a, s, kind, b in cat}
G16 = foot['b6561_3297'][16]; F = six['b6561_3297']
companion = set(re.findall(r': CompanionBook (\w+)', read(D, 'FootData')))
assert 'b6561_3297' in companion and [x for x, y in foot['b6561_3297']] != [x for x, y in foot['b81_28']]
siximg = [(int(i), int(a), int(s)) for i, a, s in re.findall(r'\| ray(\d+) \(t : ℕ\) \(six : \((\d+)\+(\d+)\*t\)%4608=946\)', read(D, 'TwoFamilyLower'))]
assert len(siximg) == 14
used = set(re.findall(r': Used (\w+)', read(D, 'TwoFamilyIndependentOneBooks')))
tickets = {}
for path in sorted(Path(D).glob('Row314IndependentOwnOneData[0-9]*.lean')) + sorted(Path(D).glob('Row314JointOwnOneData[0-9]*.lean')):
    for k, rhs in re.findall(r'def (\w+) : List (?:Row314FootOne\.)?Ticket := \[([^\n]+)', path.read_text()):
        assert k not in tickets
        tickets[k] = [(int(a), int(s)) for a, s, c, b in re.findall('⟨' + GATE + ',', rhs)]
assert used <= set(tickets), sorted(used - set(tickets))[:5]
print('    Used ticket books %d, tickets %d; SixImages rays %d' % (len(used), sum(len(tickets[k]) for k in used), len(siximg)))
def sub946(a, s):
    """sub-ray of a+s*n on which the value is 946 mod 4608 (None if empty)"""
    return crt_sub(a, s, 946, 4608)
for e in (0, 1, 2):
    bp = B0 + 2**30 * 3**8 * e
    assert (bp - G16[0]) % G16[1] == 0 and B1 % G16[1] == 0
    t0, tp = (bp - G16[0]) // G16[1], B1 // G16[1]
    ca, cs = F[0] + F[1] * t0, F[1] * tp                  # the unique caller b(n) with Edge b(n) B'(n)
    res = sorted({(ca + cs * n) % 4608 for n in range(8)})
    print('e = %d: gate parameter t = %d + %d n; caller b(n) = %d + %s n; b mod 4608 in %s; LegacyH1 B\' holds (gate 16 of a companion book)'
          % (e, t0, tp, ca, fac(cs), res))
    found = []
    for i, a, s in siximg:
        r = crt_sub(ca, cs, a, s)
        if r is not None and sub946(*r) is not None: found.append(('SixImages ray%d' % i, (r[0] - ca) // cs, r[1] // cs))
    for k in sorted(used):
        for gi, (a, s) in enumerate(tickets[k]):
            r = crt_sub(ca, cs, a, s)
            if r is not None and sub946(*r) is not None: found.append(('SixDonor %s[%d]' % (k, gi), (r[0] - ca) // cs, r[1] // cs))
    for kind, lab, a, s in rays:
        if kind != 'edge': continue
        r = crt_sub(ca, cs, a, s)
        if r is not None and sub946(*r) is not None: found.append(('Edge target %s[%d]' % lab, (r[0] - ca) // cs, r[1] // cs))
    from collections import Counter
    kinds = Counter(w[0].split()[0] for w in found)
    print('    CheapSix witnesses for the caller: %s' % (dict(kinds) if found else 'NONE'))
    pers = Counter(fac(w[2]) for w in found)
    print('    periods in n:', sorted(pers.items(), key=lambda z: z[0]))
    # exact density of the union of the witness classes: sieve n mod M, M = lcm of the periods
    M = 1
    for w in found: M = M * w[2] // gcd(M, w[2])
    sieve = bytearray(M)
    for nm, n0, per in found:
        sieve[n0 % per::per] = b'\x01' * len(range(n0 % per, M, per))
    cnt = sum(sieve)
    print('    Shield classes: %d of %d residues n mod %s; density %.6f' % (cnt, M, fac(M), cnt / M))
    by8 = [sum(sieve[r::8]) for r in range(8)] if M % 8 == 0 else None
    print('    count by n mod 8:', by8)
    open('shield_classes_e%d.txt' % e, 'w').write('# e=%d  witness  first_n  period\n' % e + ''.join('%s %d %d\n' % w for w in found))
