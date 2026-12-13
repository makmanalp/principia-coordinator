#!/usr/bin/env python3
"""Exact per-integer test: can ANY finite 2-adic forest with a given finite helper pool contain the integer t in a leaf?
(Dingus34, own code, stdlib, plain Python integers.)
A leaf t = r mod 2^d needs a chain of label forms that are EQUAL after d shortcut steps; at the integer t itself (d > log2 t)
"equal forms" means equal (value, k) after d steps, k = the label's 3-exponent.  Once an orbit sits on 1 -> 2 -> 1 the pair
(value, 2k - d) is periodic, so two labels are ever equal at t  iff  they have the same clock  I = 2 k_s - s,  s = first step
with value 1 (or they coalesce earlier, which gives the same I).  Hence:  t lies in a leaf of some depth  iff  the arms T(B),
T(9B-1) are joined in the graph {helper edges T(f) -- T(9f-1)} + {labels with equal I at t}.  The first such depth is found by
stepping all labels together.  If the arms are not joined, no finite forest over all t >= 0 with this pool exists (R_d >= 1 for all d).
Usage: python3 -I cover.py NAME N [OUT.tsv]   NAME in FAM; tests t = 0 .. N-1, or with N = r:BITS:COUNT:SEED random BITS-bit t."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import T, labels
FAM = {  # name: (A, S, helpers)   buyer B(t) = A + S t; helpers X + Y t, already checked by marked.py
 'n2143': (189174935314, 391378894848, [(7006478482, 14495514624), (42038874514, 86973087744)]),
 'n2526': (1791382286098, 2972033482752, [(419381690770, 695784701952), (7371943570, 12230590464), (58975548562, 97844723712),
                                         (33173746066, 55037657088), (943608776338, 1565515579392)]),
 'n2143_merge': (189174935314, 391378894848, []), 'n2526_merge': (1791382286098, 2972033482752, []),
 'k16a_merge': (2220226801426 + 2229025112064 * 306, 2229025112064 * 4096, []),
 'k16b_merge': (2220226801426 + 2229025112064 * 9778, 2229025112064 * 32768, []),
}
def pool(name):
    """n2143_safe / _sieve / _floor: pools of marked.py (<base>.pool.tsv)"""
    base, kind = name.split('_'); A, S, _ = FAM[base]; H = []
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), base + '.pool.tsv')):
        if l.startswith('#'): continue
        w = l.rstrip('\n').split('\t'); met, wit = int(w[4]), int(w[5])
        if kind == 'floor' or (kind == 'sieve' and wit == 0) or (kind == 'safe' and met == 0): H.append((int(w[1]), int(w[2])))
    return A, S, H
def run(name, N, out=None):
    A, S, H = FAM[name] if name in FAM else pool(name)
    if H: L, nc, idx = labels(A, S, H)
    else:
        r0, r1 = T(A, S), T(9 * A - 1, 9 * S); L = [(r0[0], r0[1], 0), (r1[0], r1[1], 1)]; nc = 2
    i1 = next(i for i, x in enumerate(L) if x[2] == 1)
    never = []; depth = {}; f = open(out, 'w') if out else None
    if f: f.write('# %s: B(t) = %d + %d t, %d helpers, %d labels; per t: first depth with the arms joined, or "never" and the clocks I per label\n' % (name, A, S, len(H), len(L)))
    import random
    if isinstance(N, str): _, bits, n, seed = N.split(':'); rng = random.Random(int(seed)); ts = [rng.getrandbits(int(bits)) for _ in range(int(n))]; N = '%s (random %s-bit, %s samples)' % (n, bits, n)
    else: ts = range(N)
    tot = len(ts)
    for t in ts:
        v = [a + 3**k * t for a, k, c in L]; kk = [k for a, k, c in L]; par = list(range(nc)); clock = [None] * len(L); d = 0
        def find(x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        while True:
            seen = {}
            for i in range(len(L)):
                key = (v[i], kk[i]); j = seen.setdefault(key, i)
                if j != i:
                    a, b = find(L[i][2]), find(L[j][2])
                    if a != b: par[a] = b
                if v[i] == 1 and clock[i] is None: clock[i] = 2 * kk[i] - d
            if find(0) == find(1): break
            if all(c is not None for c in clock): d = None; break
            for i in range(len(L)):
                if v[i] & 1: v[i] = (3 * v[i] + 1) >> 1; kk[i] += 1
                else: v[i] >>= 1
            d += 1
        if d is None:
            comps = {}
            for i in range(len(L)): comps.setdefault(clock[i], set()).add(L[i][2])
            # independent re-check through the clocks only
            p2 = list(range(nc))
            def f2(x):
                while p2[x] != x: x = p2[x]
                return x
            for s in comps.values():
                s = sorted(s)
                for c in s[1:]:
                    a, b = f2(s[0]), f2(c)
                    if a != b: p2[a] = b
            assert f2(0) != f2(1)
            never.append(t)
            if f: f.write('%d\tnever\t%s\n' % (t, ' '.join(str(c) for c in clock)))
        else:
            depth[d] = depth.get(d, 0) + 1
            if f: f.write('%d\t%d\n' % (t, d))
    ds = sorted(depth)
    cum = lambda m: sum(depth[d] for d in ds if d <= m)
    print('%s: t < %s: in a leaf of some depth %d (by depth 22: %d, by 63: %d, max depth %s); NEVER (arms not joined, clocks differ) %d = %.2f %%; first never-t: %s' % (
        name, N, tot - len(never), cum(22), cum(63), ds[-1] if ds else '-', len(never), 100.0 * len(never) / tot, never[:8]))
    return never
if __name__ == '__main__':
    run(sys.argv[1], sys.argv[2] if sys.argv[2].startswith('r:') else int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else None)
