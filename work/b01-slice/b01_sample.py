#!/usr/bin/env python3
"""Sampled and small-j first paying clocks for the B01 35-form graph (own code; Computed, exact per j).

usage: python3 -I b01_sample.py GRAPH.json N BITS SEED [--small M] [--trits K]
       python3 -I b01_sample.py GRAPH.json 0 0 0 --list M      lines 'j h' / 'j never' for every j < M

For N random natural j < 2^BITS: the first clock h at which the class j + 2^h n is paid by an ordinary
meeting of a left and a right form (same intercept, same slope), followed until every form sits on the
cycle 1,2 (after that nothing changes, so 'never' is decided exactly for that j, given the 35 forms).
--small M: the same for every j < M.   --trits K: K random checks that refining j modulo 3^t (t <= 40)
neither creates nor destroys a paid class (endpoints n = 0, 1 on j = c + 2^h 3^t n).
"""
import sys, os, random, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import b01_forest as bf
a = sys.argv[1:]; G, R0, RS, forms, nL = bf.load(a[0]); N, BITS, SEED = int(a[1]), int(a[2]), int(a[3])
TH = [29, 33, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 256, 384, 512, 1024, 10**9]
def report(tag, firsts):
    n = len(firsts); never = sum(1 for h in firsts if h is None)
    print(tag, 'samples', n)
    for t in TH:
        c = sum(1 for h in firsts if h is not None and h <= t)
        print('  paid by clock %s: %d (%.4f)' % ('any' if t == 10**9 else t, c, c/n))
    print('  never paid by these 35 forms: %d (%.4f)   largest first clock: %s' % (never, never/n, max((h for h in firsts if h is not None), default=None)))
if N:
    rng = random.Random(SEED)
    report('random j < 2^%d seed %d:' % (BITS, SEED), [bf.first(R0, RS, forms, nL, rng.randrange(1 << BITS)) for _ in range(N)])
if '--small' in a:
    M = int(a[a.index('--small')+1]); fs = [bf.first(R0, RS, forms, nL, j) for j in range(M)]
    report('every j < %d:' % M, fs)
    print('  first 40 never-paid j:', [j for j, h in enumerate(fs) if h is None][:40])
if '--list' in a:   # one line "j h" (class j + 2^h n paid at clock h) or "j never" for every j < M; nothing else on stdout
    M = int(a[a.index('--list')+1])
    for j in range(M):
        h = bf.first(R0, RS, forms, nL, j); print(j, 'never' if h is None else h)
if '--trits' in a:
    K = int(a[a.index('--trits')+1]); rng = random.Random(SEED+1); agree = 0; paid = 0
    def aff(c, mod, h):   # paid on j = c + mod*n at clock h, tested at n = 0 and n = 1
        e = lambda f: (bf.Tk(f[0]*(R0+RS*c)+f[1], h), bf.Tk(f[0]*(R0+RS*(c+mod))+f[1], h))
        R = {e(f) for f in forms[nL:]}
        return any(e(f) in R for f in forms[:nL])
    for _ in range(K):
        h = rng.randrange(20, 34); t = rng.randrange(1, 41); c = rng.randrange(1 << 70)
        x = aff(c, 1 << h, h); y = aff(c, (1 << h)*3**t, h); paid += x; agree += (x == y)
    print('trit refinement: %d random (c, h in 20..33, t in 1..40): paid on 2^h-class %d, same answer on the 2^h 3^t subclass %d/%d' % (K, paid, agree, K))
