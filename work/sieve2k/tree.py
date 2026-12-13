#!/usr/bin/env python3
"""Sieve -> Merge -> one-helper tree on a buyer ray B(t) = Bc + Bs t.  Dingus30, stdlib, exact integers, own code
(helper finder: ../ray29/engine.py, ours).  Nothing from notes or chat is executed.

Usage: pypy3 -I tree.py NAME Bc Bs --wit FILE|none [--sub r m] --D depth [--imax I] [--tsv depth] [--sample N seed maxdepth]
  --wit FILE : witness file of sieve.py (2-adic periods are used as the stage-1 sieve on t; others are listed and ignored)
  --sub r m  : first restrict to t = r + m s (the tree then runs on s with no sieve: every class may hold a Source)
  --imax I   : stage 3 on; a helper is searched within I backward shortcut steps of each arm vertex on the branch
  --L n      : search only at depths divisible by n (candidates found earlier are carried down the branch and still tested)
Stages at a class t = r mod 2^d (parameter s, t = r + 2^d s):
  1 sieve : no 2-adic witness class meets r mod 2^d  -> status nosource   (superset test: lower cutoffs ignored)
  2 merge : T^j(B) = T^j(9B-1) as affine forms in s, j = v2(Bs) + d       -> status merged
  3 helper: one Floor ticket f + e s (Interior or Direct catalogue of engine.py; f = 2098 mod 2304, never Raised,
            f + e s < 2^30 B for all s >= 0) with (f ~ B and 9f-1 ~ 9B-1) [type S] or (9f-1 ~ B and f ~ 9B-1) [type X],
            ~ meaning equal affine forms after forced shortcut steps                -> status helper
  4 otherwise split by the next binary digit of t.
Output: NAME.rd.tsv (depth, stage, open count), NAME.classes.tsv (ray, depth, residue, modulus, status), NAME.helpers.tsv."""
import sys, os, time, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ray29'))
import engine
from engine import T, child, POW3
def opt(name, n, default=None):
    if name in sys.argv:
        i = sys.argv.index(name); return sys.argv[i + 1:i + 1 + n]
    return default
NAME, Bc, Bs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
wit = opt('--wit', 1)[0]; sub = opt('--sub', 2); D = int(opt('--D', 1)[0]); imax = int(opt('--imax', 1, ['0'])[0])
TSV = int(opt('--tsv', 1, ['16'])[0]); samp = opt('--sample', 3); LV = int(opt('--L', 1, ['1'])[0])
W = []
if wit != 'none':
    for l in open(wit):
        if l.startswith('#'): continue
        w = l.split(); r, p = int(w[6]), int(w[7])
        if p & (p - 1) == 0: W.append((r % p, p.bit_length() - 1, w[5]))
        else: sys.stderr.write('non-2-adic witness left to a separate run: %s t = %d mod %d\n' % (w[5], r, p))
if sub:
    r0, m0 = int(sub[0]), int(sub[1]); Bc, Bs = Bc + Bs * r0, Bs * m0; W = []
SIEVE = bool(W)
engine.B0, engine.B1 = Bc, Bs
V2 = engine.val(Bs, 2)
F = engine.Finder() if imax else None
def arms(r, d):
    x = T(Bc + Bs * r, Bs << d); y = T(9 * (Bc + Bs * r) - 1, 9 * Bs << d)
    assert x[2] == y[2] == V2 + d
    return (x[0], x[1]), (y[0], y[1])
def helpers_at(X, Y, r, d):
    """new one-helper candidates at the class: list of (free end vertex, target arm index, typ, f, e, idx)"""
    out = []
    for ai, V in ((0, X), (1, Y)):
        for f, e, side, idx in F.search(V[0], V[1], r, d, imax):
            F.check_helper(f, e, idx, r, d)
            a = T(f, e)[:2]; b = T(9 * f - 1, 9 * e)[:2]
            assert (a if side == 0 else b) == V
            free = b if side == 0 else a
            typ = 'S' if ai == side else 'X'
            out.append((free, 1 - ai, typ, f, e, idx))
    return out
st = {'nodes': 0, 'search': 0}
def step(r, d, X, Y, pend):
    """returns (status, info, pend') for a sieve-passing class; pend maps (free vertex, target) -> helper record"""
    if X == Y: return 'merged', None, None
    if not imax: return 'open', None, None
    for (free, tg), rec in pend.items():
        if free == (Y if tg else X): return 'helper', rec, None
    if d % LV: return 'open', None, pend
    st['search'] += 1
    for free, tg, typ, f, e, idx in helpers_at(X, Y, r, d):
        rec = (typ, f, e, idx, r, d)
        if free == (Y if tg else X): return 'helper', rec, None
        pend.setdefault((free, tg), rec)
    return 'open', None, pend
def down(pend, bit):
    q = {}
    for (free, tg), rec in pend.items(): q.setdefault((child(free, bit), tg), rec)
    return q

if samp:
    # random branches: uniform over the sieve-surviving mass (a witness class chosen with probability ~ its mass, or the root)
    N, seed, maxd = int(samp[0]), int(samp[1]), int(samp[2]); rng = random.Random(seed)
    tot = sum(2.0**-p for r, p, n in W) if SIEVE else 1
    res = []; hrec = []; t00 = time.time()
    for it in range(N):
        if SIEVE:
            x = rng.random() * tot
            for r, p, n in W:
                x -= 2.0**-p
                if x <= 0: break
        else: r, p = 0, 0
        d = p; X, Y = arms(r, d); pend = {}
        while True:
            s, info, pend = step(r, d, X, Y, pend if pend is not None else {})
            if s != 'open' or d >= maxd: break
            bit = rng.getrandbits(1); r += bit << d; d += 1
            X = child(X, bit); Y = child(Y, bit)
            if imax: pend = down(pend, bit)
        res.append((s, d, r))
        if s == 'helper':
            typ, f, e, idx, rf, df = info
            sh = (r - rf) >> df
            hrec.append('%d\t%d\t%s\t%d\t%d\t%s\t%d\t%d\n' % (r, d, typ, f + e * sh, e << (d - df), F.cat[idx][1], rf, df))
        if it % 20 == 19: sys.stderr.write('sample %d %.0fs\n' % (it + 1, time.time() - t00)); sys.stderr.flush()
    with open(NAME + '.sample.tsv', 'w') as fh:
        fh.write('# status\tdepth\tresidue   (random branch from the sieve-surviving mass; imax %d; maxdepth %d)\n' % (imax, maxd))
        for s, d, r in res: fh.write('%s\t%d\t%d\n' % (s, d, r))
    with open(NAME + '.helpers.tsv', 'w') as fh:
        fh.write('# class_residue\tclass_depth\ttype\thelper_const\thelper_slope_in_s\tticket\tfound_at_residue\tfound_at_depth\n')
        for x in hrec: fh.write(x)
    with open(NAME + '.classes.tsv', 'w') as fh:
        fh.write('# ray\tdepth\tresidue\tmodulus\tstatus   (sampled branches only)\n')
        for s, d, r in res: fh.write('%s\t%d\t%d\t%d\t%s\n' % (NAME, d, r, 1 << d, s))
    for s in ('merged', 'helper', 'open'):
        ds = sorted(d for ss, d, r in res if ss == s)
        print('%s: %d of %d%s' % (s, len(ds), N, '' if not ds else '; depth min %d median %d max %d' % (ds[0], ds[len(ds) // 2], ds[-1])))
    for dd in (20, 24, 28, 32, 36, 40, 50, 60, 80, 100):
        if dd <= maxd: print('  still open at depth %d: %d of %d' % (dd, sum(1 for ss, d, r in res if d > dd or (ss == 'open' and d >= dd)), N))
    sys.exit(0)

S = [0] * (D + 1); M = [0] * (D + 1); H = [0] * (D + 1)
leaf = {'nosource': [0] * (D + 1), 'merged': [0] * (D + 1), 'helper': [0] * (D + 1)}
cls = open(NAME + '.classes.tsv', 'w'); cls.write('# ray\tdepth\tresidue\tmodulus\tstatus   (leaves to depth %d, open classes at depth %d and at the cap %d if small)\n' % (TSV, TSV, D))
hf = open(NAME + '.helpers.tsv', 'w'); hf.write('# class_residue\tclass_depth\ttype\thelper_const\thelper_slope_in_s\tticket\tfound_at_residue\tfound_at_depth   (t = residue + 2^depth s; helper = const + slope s)\n')
def count_sieve(r, d, wl):
    S[d] += 1
    if not SIEVE or any(p <= d for rr, p, n in wl):
        for dd in range(d + 1, D + 1): S[dd] += 1 << (dd - d)
        return
    if d == D: return
    for bit in (0, 1):
        r2 = r + (bit << d); w2 = [w for w in wl if (w[0] - r2) % (1 << min(d + 1, w[1])) == 0]
        if w2: count_sieve(r2, d + 1, w2)
count_sieve(0, 0, W)
t00 = time.time()
X0, Y0 = arms(0, 0)
stack = [(0, 0, X0, Y0, W, {}, False)]
hardest = None
while stack:
    r, d, X, Y, wl, pend, hmode = stack.pop(); st['nodes'] += 1
    if st['nodes'] % 200000 == 0: sys.stderr.write('nodes %d searches %d stack %d %.0fs\n' % (st['nodes'], st['search'], len(stack), time.time() - t00)); sys.stderr.flush()
    if X == Y:
        if not hmode:
            leaf['merged'][d] += 1
            if d <= TSV: cls.write('%s\t%d\t%d\t%d\tmerged\n' % (NAME, d, r, 1 << d))
        continue
    M[d] += 1
    if not hmode:
        s, info, pend = step(r, d, X, Y, pend)
        if s == 'helper':
            leaf['helper'][d] += 1; hmode = True
            typ, f, e, idx, rf, df = info
            sh = (r - rf) >> df; fc, fe = f + e * sh, e << (d - df)
            hf.write('%d\t%d\t%s\t%d\t%d\t%s\t%d\t%d\n' % (r, d, typ, fc, fe, F.cat[idx][1], rf, df))
            if d <= TSV: cls.write('%s\t%d\t%d\t%d\thelper\n' % (NAME, d, r, 1 << d))
        else:
            H[d] += 1
            if d == TSV or (d == D and D - TSV <= 6): cls.write('%s\t%d\t%d\t%d\topen\n' % (NAME, d, r, 1 << d))
            if d == D and (hardest is None or r < hardest): hardest = r
    if d == D: continue
    for bit in (1, 0):
        r2 = r + (bit << d)
        if SIEVE:
            w2 = [w for w in wl if (w[0] - r2) % (1 << min(d + 1, w[1])) == 0]
            if not w2:
                if not hmode:
                    leaf['nosource'][d + 1] += 1
                    if d + 1 <= TSV: cls.write('%s\t%d\t%d\t%d\tnosource\n' % (NAME, d + 1, r2, 1 << (d + 1)))
                continue
        else: w2 = wl
        stack.append((r2, d + 1, child(X, bit), child(Y, bit), w2, down(pend, bit) if (imax and not hmode) else None, hmode))
cls.close(); hf.close()
with open(NAME + '.rd.tsv', 'w') as fh:
    fh.write('# depth\tstage\topen count   (classes t mod 2^depth that may still hold a Source; stages cumulative: sieve, +merge, +helper)\n')
    print('%s: B = %d + %d s%s; depth cap %d; imax %d; nodes %d; helper searches %d; %.0fs' % (NAME, Bc, Bs, ' (sub-ray)' if sub else '', D, imax, st['nodes'], st['search'], time.time() - t00))
    print(' d   sieve   +merge  +helper | leaves: nosource merged helper | open mass after merge / helper')
    for d in range(D + 1):
        fh.write('%d\tsieve\t%d\n%d\tmerge\t%d\n' % (d, S[d], d, M[d]))
        if imax: fh.write('%d\thelper\t%d\n' % (d, H[d]))
        print('%2d %9d %9d %9s | %8d %8d %8d | %.3e %s' % (d, S[d], M[d], H[d] if imax else '-', leaf['nosource'][d], leaf['merged'][d], leaf['helper'][d], M[d] / 2.0**d, '%.3e' % (H[d] / 2.0**d) if imax else ''))
