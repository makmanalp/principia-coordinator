#!/usr/bin/env python3
"""Cross-checks and controls for our B19 row 4 implementation.

usage: python3 -I b19_controls.py GRID.tsv.gz GRID.txt BIN TMPDIR
 A. bit-for-bit: Python literal reference vs C (fast and --literal) on slices of every assigned shard
    (low, middle, top of the 2^29 range), comparing the class byte per k (0 unpaid / 1 old / 2 new).
 B. literal masks: Python with ALL 6341 congruences tested per t (no compatibility prefilter) vs C.
 C. planted/negative: (0) intercept +1 is invisible (consecutive integers coalesce), (1) bump one buyer
    intercept by 2 or 3, (2) bump the issuer upper intercept by 2 or 3, (3) drop one
    compatible congruence, (4) shard 137 without its m=64 congruence.  Counts must move, and move the
    same way in both implementations.
 D. whole progression: for NEW k, the witnessing equality holds at t + n 2^37 for n = 0..6 (literal).
"""
import sys, subprocess, hashlib, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import b19_ref as R

gz, txt, binp, tmp = sys.argv[1:5]
G = R.load(gz)
ok = True

def py(r, k0, k1, masks=None, forms=None, allmasks=False):
    H = dict(G)
    if forms is not None: H['forms'] = forms
    ms = G['masks'] if masks is None else masks
    if not allmasks:
        ms = [(al, m) for al, m in ms if (al - r) % min(m, 256) == 0]
    out = bytearray()
    for k in range(k0, k1):
        t = r + 256*k
        out.append(1 if R.is_old(H, t, ms) else 2 if R.is_new(H, t) else 0)
    return bytes(out)

def cc(r, k0, k1, *extra):
    d = os.path.join(tmp, 'ctl.bin')
    subprocess.run([binp, txt, str(r), str(k0), str(k1), '--dump', d] + list(extra), check=True, capture_output=True)
    return open(d, 'rb').read()

def cnt(b): return (b.count(1), b.count(2))

def check(name, cond, info=''):
    global ok
    ok &= bool(cond)
    print('PASS' if cond else 'FAIL', name, info, flush=True)

rng = random.Random(20261215)
# A
for r in (136, 137, 138, 139):
    for k0, n in ((0, 1 << 16), (rng.randrange(1 << 29) & ~0xfff, 1 << 13), ((1 << 29) - (1 << 13), 1 << 13)):
        p = py(r, k0, k0+n); c = cc(r, k0, k0+n); l = cc(r, k0, k0+n, '--literal')
        check('A r=%d k=[%d,+%d)' % (r, k0, n), p == c == l, 'old,new=%s sha=%s' % (cnt(p), hashlib.sha256(p).hexdigest()[:12]))
# B
for r in (136, 137, 138, 139):
    k0 = rng.randrange(1 << 29) & ~0xff
    p = py(r, k0, k0+512, allmasks=True); c = cc(r, k0, k0+512)
    check('B all 6341 congruences r=%d k=[%d,+512)' % (r, k0), p == c, 'old,new=%s' % (cnt(p),))
# C
r, k0, n = 136, 0, 1 << 14
base = py(r, k0, k0+n)
# +1 on an intercept is NOT a valid negative control here: on these shards F_13(t) = 173 and F_1(t) = 177 mod 256,
# and x, x+1 coalesce within 8 steps on those classes (same odd count), so the perturbed form is the same function.
for j in (13, 1):
    f = list(G['forms']); f[j] = (f[j][0] + 1, f[j][1])
    p = py(r, k0, k0+n, forms=f); c = cc(r, k0, k0+n, '--bump-form', str(j), '1')
    a, e = G['forms'][j]
    co = all(R.Tk(a + 3**e*(r + 256*k), 8) == R.Tk(a + 1 + 3**e*(r + 256*k), 8) for k in range(0, 4096))
    check('C0 bump form %d intercept +1 is invisible (T^8 x = T^8 (x+1) on the shard)' % j, p == c == base and co, 'new %d -> %d' % (cnt(base)[1], cnt(p)[1]))
for name, j, d in (('C1 bump buyer form 13 intercept', 13, 2), ('C1 bump buyer form 13 intercept', 13, 3), ('C1 bump buyer form 12 intercept', 12, 2),
                   ('C2 bump issuer upper (form 1) intercept', 1, 2), ('C2 bump issuer upper (form 1) intercept', 1, 3)):
    f = list(G['forms']); f[j] = (f[j][0] + d, f[j][1])
    p = py(r, k0, k0+n, forms=f); c = cc(r, k0, k0+n, '--bump-form', str(j), str(d))
    check('%s +%d (r=136)' % (name, d), p == c and p != base and cnt(p)[1] != cnt(base)[1], 'new %d -> %d' % (cnt(base)[1], cnt(p)[1]))
idx = [i for i, (al, m) in enumerate(G['masks']) if (al - r) % min(m, 256) == 0]
i0 = min(idx, key=lambda i: G['masks'][i][1])
ms = [x for i, x in enumerate(G['masks']) if i != i0]
n2 = 1 << 12
k2 = ((G['masks'][i0][0] - r)//256) % (G['masks'][i0][1]//256)   # the first k that congruence pays
base2 = py(r, k2, k2+n2)
p = py(r, k2, k2+n2, masks=ms); c = cc(r, k2, k2+n2, '--drop-mask', str(i0))
check('C3 drop congruence #%d %s (r=136)' % (i0, G['masks'][i0]), p == c and cnt(p)[0] < cnt(base2)[0], 'old %d -> %d, new %d -> %d' % (cnt(base2)[0], cnt(p)[0], cnt(base2)[1], cnt(p)[1]))
r = 137
i1 = [i for i, (al, m) in enumerate(G['masks']) if m <= 256 and (al - r) % m == 0]
check('C4a shard 137 has exactly one congruence with m <= 256', len(i1) == 1, str([G['masks'][i] for i in i1]))
base = py(r, 0, n)
ms = [x for i, x in enumerate(G['masks']) if i != i1[0]]
p = py(r, 0, n, masks=ms); c = cc(r, 0, n, '--drop-mask', str(i1[0]))
check('C4b shard 137 all OLD; without that congruence it is not', cnt(base) == (n, 0) and p == c and cnt(p)[0] < n, 'old,new %s -> %s' % (cnt(base), cnt(p)))
# D
D = G['depth']; bad = 0; seen = 0
for r in (136, 138, 139):
    b = py(r, 0, 2048)
    for k, v in enumerate(b):
        if v != 2: continue
        t = r + 256*k; seen += 1
        E0 = [(R.Tk(a + 3**e*t, D), R.Tk(a + 3**e*(t + (1 << D)), D)) for a, e in G['forms']]
        pairs = [(i, j) for i in range(14) for j in range(i+1, 14) if E0[i] == E0[j]]
        for nn in range(2, 7):
            tt = t + nn*(1 << D)
            E = [R.Tk(a + 3**e*tt, D) for a, e in G['forms']]
            bad += any(E[i] != E[j] for i, j in pairs)
check('D equal pairs at t, t+2^37 stay equal at t+n*2^37, n=2..6', bad == 0 and seen > 0, 'NEW k tested %d' % seen)
print('ALL PASS' if ok else 'SOME FAIL')
