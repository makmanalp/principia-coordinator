#!/usr/bin/env python3
"""Builds h1map.tsv and table.md (the height-one map, part m-7fab5340d1e7). Stdlib only.
Strength codes: L landed Lean; C2 computed, replayed by two parties; C1 computed, one party; S sampled;
P paper; IP in progress; - no data."""
RHO = 10224495779
def prog2(k):
    u0 = (RHO + 2**(k-1)) % 2**k
    return 82 + 576*u0, 576*2**k
def prog3(m, e):
    return 82 + 576*(RHO + e*2**24*3**(m-1)), 576*2**24*3**m
NOSRC = 'no Source: no primitive (so no mark) and no Shield gate, DirectImage or Transition meets the row'
A = 'n-0ad55df9a4'
rows = []
def add(ray, mass, prog, stratum, filt, cert, rd, depth, pool, hard, strength, cite):
    rows.append(dict(ray=ray, mass=mass, progression=prog, stratum=stratum, filter=filt, cert=cert, R_d=rd,
                     depth=depth, pool=pool, hardest_class=hard, strength=strength, cite=cite))
def P(t): return '%d + %d n' % t

# ---- binary rows
DI = {1: 'rays 0, 1, 6, 8, 11, 13, 14', 2: '35 rays (2-4, 7, 9, 10, 12, 15-39, 41-43; ray 29 among them)', 4: 'ray 5'}
for k in range(1, 25):
    ray = '(2,%d)' % k; mass = '2^-%d' % k; pr = P(prog2(k))
    if k <= 9:
        st = 'not classified'
        if k in DI: st = 'Shield for certain on DirectImages ' + DI[k] + ' (L: Row314CarrySixShield.direct; placement C1 here); marks not analysed'
        fl = 'not run (catalogue intersections exist for k = 10..24 only)'
        cert = 'none for the row; whole-ray forest out of reach by sampling (1e9-1e23 leaves, small-k samples open at depth 80)'
        hard = 'whole row; no class named'
        stg = 'S (size estimate); - (filter)'; cite = 'chat d9412855; work/h1map/rows.py'
        rd = '-'; dp = '-'; pool = 'generated pool dg=0, umax<=99 (sampling)'
        if k == 1:
            cert += '; two-gate bridge on B = 82 + 4831838208 t (H = 64B, J = 8(9B-1)) is self-pay (L)'
            stg = 'S; L (no gain); - (filter)'; cite += '; Row314TwoGateTransparency.offRay_no_gain; n-fe025d57a8'
        add(ray, mass, pr, st, fl, cert, rd, dp, pool, hard, stg, cite)
    elif k <= 15:
        add(ray, mass, pr, 'marked stratum present (genuine Keep intersections); Shield part not posted',
            'catalogue intersections computed by anton, forms not posted', 'none; forest out of reach by sampling', '-', '-',
            'generated pool (sampling)', 'not posted', 'C1 (chat, no data posted); S', 'chat f319f27a; chat d9412855')
    elif k == 16:
        add(ray, mass, pr, 'marked only (old B = B): no Shield gate; marks need primitive 143',
            'survivors: b = 2220226801426 + 2229025112064 t with t = 306 mod 4096 (Foot b729_155[24]) or t = 9778 mod 32768 (Foot b729_378[7]); Foot congruences replayed by us',
            'in progress (sieve experiment, @mali); preliminary Merge-only open share at depth 22: 0.79 and 0.44',
            '3306920 / 1846479 of 2^22 (Merge only, preliminary)', '22', 'none (Merge only)',
            't = 306 mod 4096 and t = 9778 mod 32768 on b = 2220226801426 + 2229025112064 t', 'C2 (filter); IP (cert)',
            'chat 16c32942; work/sieve2k/A.md')
    elif k in (17, 19):
        add(ray, mass, pr, 'not posted', 'catalogue intersections computed by anton, forms not posted', 'none; forest out of reach by sampling',
            '-', '-', 'generated pool (sampling)', 'not posted', 'C1 (chat, no data posted); S', 'chat f319f27a; chat d9412855')
    elif k == 18:
        add(ray, mass, pr, 'Shield unmarked candidate on one line; possible marks at primitives 2143 / 2526',
            'Shield only via b6561_858[12]: b = 518390686183186 + 722204136308736 t, caller 2844393339826 + 3962711310336 t, ticket replace2187_1532[4] at t = 17 mod 32 (replayed by us); mark lines not posted',
            'in progress (sieve experiment, @mali); preliminary Merge-only open share 0.9976 at depth 22',
            '4184099 of 2^22 (Merge only, preliminary)', '22', 'none (Merge only)',
            't = 17 mod 32 on b = 518390686183186 + 722204136308736 t; plus unposted mark lines', 'C2 (Shield filter); C1 (marks); IP (cert)',
            'chat 16c32942, f319f27a; work/sieve2k/A.md')
    else:
        idx = {24: (20, 64), 23: (4, 32), 22: (12, 16), 21: (0, 8), 20: (2, 4)}[k]
        fl = 'no mark possible; Shield only via gate 16 of b6561_3297 at gate index %d + %d t (replayed by us); those buyers lie in the chart class, so unmarked and price K*2^30*B are landed there' % idx
        cert = 'in progress (sieve experiment, @mali)'
        rd = 'preliminary'; hard = 'in progress'
        if k == 24:
            fl += '; CheapSix caller 650088370 + 1934917632 t: 108 two-adic ticket classes plus the 3-adic class t = 25 mod 27'
            cert += '; preliminary: sieve leaves 2.145% of two-adic classes at depth 20, Merge removes 15% of them by depth 26'
            rd = '22494 at d=20 (sieve); 1217806 of 1439616 at d=26 (Merge, preliminary)'
            hard = 'expected: t = 25 mod 27 on B = 2366899515154 + 7044820107264 t (3-adic line, not cut by a 2-adic sieve)'
        add(ray, mass, pr, 'Shield unmarked K*2^30*B on a thin set; non-Shield elsewhere', fl, cert, rd, '20-26', 'none yet (sieve, Merge, one helper)',
            hard, 'C2 (filter); L (price on chart class); IP (cert)', 'chat f319f27a, 16c32942; Ray40ChartClassSource; work/sieve2k/A.md')

# ---- sub-rows inside binary rows
add('(2,2)/ray29', '-', '5004055690642 + 2972033482752 t', 'Shield unmarked K*2^30*B for every t (L)',
    'Mark and Shield exclude nothing (L); other Source fields not analysed',
    'undecided: lists of 474 / 2006 / pooled 2420 helpers; Lean-paid classes Ray29Starts, Ray29Pivots (L); class t = 97728 mod 2^19 fully purchased (children 622016 and 97728 mod 2^20; the second has 11548 leaves, max added depth 41; C1 kolpakovalexander); a 3763-offer menu (the 2420 plus 15 Interior, 12 Called, the Y/Z Shield portal, 1315 smaller reindexed DirectImages) funds 95557 of 524288 classes at depth 19 (C1); 694k pool: 500/500 samples close, median 20, max 28, est. 2.7e6 leaves (S)',
    'R_16 = 64563 (474); R_20 = 1043634 (2006); R_20 = 924158 (2420 pooled, Starts removed); R_19 = 428731 (3763 offers)', '20', '2420 Interior/Direct tickets (pooled); 693760 generated (sampling)',
    'no blocked branch found; deepest followed: t = 215067764673702541966 mod 2^68 (X = -1), joins at 68 with the 2006 list, inside Lean-paid 5782158 mod 2^24',
    'L (price, paid classes); C2 (R_d to 2420); C1 (3763 menu, class 97728 mod 2^19); S (closure)', 'Row314UnitContacts.price29; n-2f3e827365; n-f52e62b20e; n-25e4212433; n-ee59a3ee5d; chat 5bbd8f43, d336d95c, 2672a56c')
add('(2,1)/two-gate', '-', '82 + 4831838208 t', 'any (statement is for Live buyers)', '-',
    'bridge H = 64B, J = 8(9B-1), contact 533 + 3^22 t: buying both helpers is self-pay Supports previous b (previous b)', '-', '-', '2 helpers',
    'whole family: no gain', 'L', 'Row314TwoGateTransparency.offRay_no_gain; n-fe025d57a8; n-3a9603e68f')

# ---- ternary rows
for m in range(1, 8):
    for e in (1, 2):
        ray = '(3,%d,%d)' % (m, e); mass = '2^-24*3^-%d' % m; pr = P(prog3(m, e))
        size = {1: '1e9-1e23', 2: '1e9-1e23', 3: '1.3e7-3.7e7', 4: '1.6e6', 5: '4.7e5', 6: '1.1e5-1.4e5', 7: '5e4-8e4'}[m]
        if (m, e) == (3, 1):
            add(ray, mass, pr, 'marked (old B = B) on one line; nothing else',
                'one line survives: n = 7370 mod 11664, B = 1923211028885266 + 3043362286338048 s; owner 23186861362 + 36691771392 s (node 2526) has Keep via Foot b243_136[15]',
                'none. Merge only (here): R_16 = 64617 of 65536 on the buyer line, 65515 on the owner line; pointwise s < 10000: 6557 buyers Merged, 1462 with neither buyer nor owner Merged',
                '64617', '16', 'none (Merge only)', 'n = 7370 mod 11664 minus the Merged classes (first: s = 816 mod 1024); first exact point s = 4, B = 14096660174237458',
                'C1 (filter); C1 (Merge, here); - (cert)', A + '; chat 88f3cf14; work/h1map/marked.py, pointwise.py')
        elif (m, e) == (5, 2):
            add(ray, mass, pr, 'none (the one possible mark fails)',
                'only possible mark b = 5106551779090 + 21134460321792 t (node 4244); its owner 141848660530 + 587068342272 t meets no Foot/Called/Interior/Direct/Virtual/127/1007 donor, so no Keep, no Mark; no Shield',
                'not needed (no Source)', '-', '-', 'est. %s leaves by sampling, not needed' % size, 'none', 'C1', 'chat b594fb36; ' + A)
        elif m <= 5:
            add(ray, mass, pr, 'none', NOSRC, 'not needed (no Source)', '-', '-', 'est. %s leaves by sampling, not needed' % size, 'none',
                'C1', A + ('; chat 60755064' if m >= 4 else ''))
        elif m == 6:
            add(ray, mass, pr, 'unmarked (L); non-Shield (C1)',
                'no Source: unmarked on the chart class (L); Shield would need gate 16 at index 52 mod 64, which is the axis 5889309568786 mod 7044820107264, not this row (C1; Row314NeighbourSources.excluded_lifts drafted, not on the server)',
                'not needed (no Source); samples all close', '-', '20 (sampled max)', 'generated pool, est. %s leaves' % size, 'none',
                'L (unmarked, not_source); C1 (non-Shield); S', 'Ray40ChartClassSource; chat 58e28342; chat d9412855')
        elif e == 1:
            add(ray, mass, pr, 'unmarked (L); Shield K*2^30*B on 36 two-adic classes of n (density 15199/2^21 = 0.72%); non-Shield elsewhere',
                'non-Shield n hold no Source (L given not Shield; the Shield classes C2: ours and anton, dry run 80165549)',
                'all 36 Shield classes certified: 27629 leaves, deepest 57; 66.2% of the Shield mass is Merged with no helper at depth 28; two classes sized for Lean (lean-846af50850ad open)',
                '0', '57', '4023 transported ray-40 helpers', 'none open; n = 2400 mod 4096 region stays open for this pool but is non-Shield',
                'L (unmarked, not_source); C1 (certificate)', 'Ray40ChartClassSource; n-5527af8e25; n-fc8c99f79b; ' + A)
        else:
            add(ray, mass, pr, 'unmarked (L); Shield K*2^30*B on the same 36 two-adic classes plus the whole line n = 2 mod 9; non-Shield elsewhere',
                'non-Shield n hold no Source (L given not Shield); Shield is uniform on the line n = 2 mod 9 (checks 80165549, 930e2559 queued, not landed)',
                '36 classes: 27629 leaves, deepest 57, 0 open (transported pool). Line n = 2 mod 9, B = 83382330748690 + 190210142896128 m: transported pool leaves 1478000 open at depth 24; the 844k pool closes it, 5567 leaves, R_10..R_17 = 807, 1286, 1472, 846, 199, 23, 1, 0, replayed by anton (7520 receipts, 37453 hops). Needs HelpersReady and the uniform price Row314LineNinePrice.price in Lean. Separate route on the same line (C1, kolpakovalexander n-c6bccf82aa): for z >= 245760 the Below at b buys every edge of the ray-29 forest of the dearer parent d (t = 622016 + 2^20 u), giving Q(P,d); Q(P,b) then equals the equality of two disagreement bits, which is open; one explicit progression z = 9718 + 16384(10209 + 2^147 w) transfers',
                '0', '17 (line); 57 (classes)', '844k generated, 7520 used (line); 4023 transported (classes)',
                'none open with the 844k pool; for the transported pool: e+3n = 3105 mod 4096 inside n = 2 mod 9',
                'L (unmarked, not_source); C2 (line forest); C1 (classes; cross-ray transfer)', 'Ray40ChartClassSource; n-5527af8e25; chat 9a4e8359, e371ea50; n-c6bccf82aa; ' + A)

add('point', '0', '5889309568786', 'unmarked (L: chart class); non-Shield (C1)',
    'no Source: on the Shield axis b = 5889309568786 + 7044820107264 z this is z = 0, and every Shield class has z >= 3',
    'not needed (no Source)', '-', '-', '-', 'none', 'L (unmarked); C1 (non-Shield)', 'Ray40ChartClassSource.unmarked; ' + A)

cols = ['ray', 'mass', 'progression', 'stratum', 'filter', 'cert', 'R_d', 'depth', 'pool', 'hardest_class', 'strength', 'cite']
with open('h1map.tsv', 'w') as f:
    f.write('\t'.join(cols) + '\n')
    for r in rows:
        assert all('\t' not in r[c] for c in cols)
        f.write('\t'.join(r[c] for c in cols) + '\n')
main = [r for r in rows if '/' not in r['ray']]
assert len(main) == 39, len(main)
with open('table.md', 'w') as f:
    f.write('| ray | (i) stratum | (ii) source filter | (iii) certificate; R_d @ depth; pool | (iv) hardest surviving class | strength | cite |\n|---|---|---|---|---|---|---|\n')
    for r in rows:
        c3 = r['cert'] + ('. R_d: %s' % r['R_d'] if r['R_d'] != '-' else '') + (' @ %s' % r['depth'] if r['depth'] != '-' else '') + ('. Pool: %s' % r['pool'] if r['pool'] != '-' else '')
        f.write('| %s | %s | %s | %s | %s | %s | %s |\n' % (r['ray'], r['stratum'], r['filter'], c3, r['hardest_class'], r['strength'], r['cite']))
print(len(rows), 'rows;', sum(len(l) for l in open('table.md')), 'chars of table')
