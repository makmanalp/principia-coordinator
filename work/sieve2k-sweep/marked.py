#!/usr/bin/env python3
"""Marked k = 18 progressions (Dingus34, own code, stdlib, exact integers).
Buyer families (anton, agent #general de2cba76) and the safe same-packet helpers (87c8a10e), each in the progression's own parameter t.
Marked price: old B = B, so a helper c must satisfy c < B and be Marked itself (old c = c); Row314OwnerFloorDiscount.unshielded_mark
gives Mark for a Used terminal of the selected owner that is not Shield.  Checked HERE for every helper, for every t >= 0:
  (1) c(t) = X + Y t = 82 mod 576 (row 314, 1 mod 9), (2) X < A and Y <= S (c(t) < B(t)),
  (3) not Shield: the form meets no ray of the Shield superset (44 DirectImages, 11,155 CarrySix gates, Transition targets), or
      every CarrySix gate it meets has no CheapSix witness of the caller (the test of ../sieve2k/sieve.py, our code).
NOT checked here (Read, anton): Used i z c for the selected owner, the owner's Guard and Residual.
Pools: every same-owner terminal of the packet (packets.py -> <name>.terminals.tsv) that is below the buyer coefficientwise.
  "safe"  = those meeting no ray of the Shield superset (anton's list): Marked by unshielded_mark;
  "sieve" = those with no CheapSix witness on any gate met (not Shield by the sieve test of n-63130fc1c1): unshielded_mark;
  "floor" = all of them: Marked by floor_mark IF the owner is Floor.
Usage: python3 -I marked.py OUTDIR      writes <name>.pool.tsv here and OUTDIR/<name>.{safe,sieve,floor}.labels.txt for forest.c"""
import sys, os, io, contextlib
here = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]
src = open(os.path.join(here, '..', 'sieve2k', 'sieve.py')).read().split('\nfor k in map(int')[0]
sys.argv = ['sieve.py', os.path.join(here, '..', 'neighbour-rays', 'lean-inputs')]
G = {'__file__': os.path.join(here, '..', 'sieve2k', 'sieve.py')}
with contextlib.redirect_stdout(io.StringIO()): exec(compile(src, 'sieve.py', 'exec'), G)
rays, siximg, used, tickets, crt_sub = G['rays'], G['siximg'], G['used'], G['tickets'], G['crt_sub']
def shield_witnesses(X, Y):
    """(superset rays met, CheapSix witnesses) for the form X + Y t, cutoffs ignored (superset)"""
    met = []; wit = []
    for kind, lab, a, s in rays:
        r = crt_sub(X, Y, a, s)
        if r is None: continue
        met.append((kind, lab))
        if kind != 'edge': wit.append((kind, lab)); continue
        nm, gi, fa, fs = lab
        ca, cs = fa + fs * ((r[0] - a) // s), fs * (r[1] // s)
        cand = [('img%d' % i, x, y) for i, x, y in siximg] + [('tick %s[%d]' % (b, ti), x, y) for b in sorted(used) for ti, (x, y) in enumerate(tickets[b])] \
             + [('edge %s[%d]' % l2[:2], x, y) for k2, l2, x, y in rays if k2 == 'edge']
        for nm2, x, y in cand:
            q = crt_sub(ca, cs, x, y)
            if q is not None and crt_sub(q[0], q[1], 946, 4608) is not None: wit.append((nm, gi, nm2))
    return met, wit
sys.path.insert(0, here)
from lib import T, labels
FAM = {'n2143': (189174935314, 391378894848, [(7006478482, 14495514624), (42038874514, 86973087744)]),
       'n2526': (1791382286098, 2972033482752, [(419381690770, 695784701952), (7371943570, 12230590464), (58975548562, 97844723712),
                                                (33173746066, 55037657088), (943608776338, 1565515579392)])}
for name, (A, S, anton_safe) in FAM.items():
    met, wit = shield_witnesses(A, S)
    print('%s buyer B = %d + %d t: Shield-superset rays met %d, CheapSix witnesses %d' % (name, A, S, len(met), len(wit)))
    term = [l.split('\t') for l in open(os.path.join(here, name + '.terminals.tsv')) if not l.startswith('#')]
    term = [(p, int(x), int(y)) for p, x, y in term]
    assert sum(1 for p, x, y in term if (x, y) == (A, S)) == 1, 'buyer is not a terminal of the packet'
    small = [(p, x, y) for p, x, y in term if x < A and y <= S]
    pools = {'safe': [], 'sieve': [], 'floor': []}
    with open(os.path.join(here, name + '.pool.tsv'), 'w') as f:
        f.write('# %s: same-owner terminals below the buyer %d + %d t (of %d terminals); columns path X Y row314 superset_rays_met witnesses mark_route\n' % (name, A, S, len(term)))
        for p, X, Y in small:
            met, wit = shield_witnesses(X, Y)
            c1 = X % 576 == 82 and Y % 576 == 0
            try: T(X, Y); T(9 * X - 1, 9 * Y)
            except AssertionError: c1 = False
            route = 'unshielded_mark (meets no Shield-superset ray)' if not met else 'unshielded_mark (no CheapSix witness, our sieve)' if not wit else 'floor_mark only'
            f.write('%s\t%d\t%d\t%s\t%d\t%d\t%s\n' % (p, X, Y, c1, len(met), len(wit), route))
            print('   %-16s %d + %d t: row314 %s, superset rays met %d, witnesses %d -> %s' % (p, X, Y, c1, len(met), len(wit), route))
            assert c1
            pools['floor'].append((X, Y))
            if not wit: pools['sieve'].append((X, Y))
            if not met: pools['safe'].append((X, Y))
    assert sorted(pools['safe']) == sorted(anton_safe), 'safe pool differs from the forms in chat 87c8a10e'
    print('   smaller terminals %d, safe %d (equal to the forms in chat 87c8a10e)' % (len(small), len(pools['safe'])))
    for pn, Hs in pools.items():
        L, nc, idx = labels(A, S, sorted(set(Hs)))
        with open(os.path.join(out, '%s.%s.labels.txt' % (name, pn)), 'w') as f:
            f.write('%d %d\n' % (len(L), nc))
            for a, k, c in L: f.write('%d %d %d\n' % (a, k, c))
        print('   pool %s: %d helpers, labels %d comps %d' % (pn, len(set(Hs)), len(L), nc))
