#!/usr/bin/env python3
"""Sieve classes and random branches.  Usage: python3 -I classes.py WITFILE|none OUT.classes.txt N SEED OUT.paths.txt
WITFILE = a witness file of ../sieve2k/sieve.py; the 2-adic witnesses (period a power of 2) give the classes t = r mod 2^p that
may hold a Source (lower cutoffs ignored: superset).  Nested classes are dropped.  The N random branches are uniform over the
union of the classes (64-bit residues); with 'none' they are uniform over all t."""
import sys, random
wit, outc, N, seed, outp = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
C = set()
if wit != 'none':
    for l in open(wit):
        if l.startswith('#'): continue
        w = l.split(); r, p = int(w[6]), int(w[7])
        if p & (p - 1) == 0: C.add((p.bit_length() - 1, r % p))
        else: sys.stderr.write('non-2-adic witness (separate ray): %s t = %d mod %d\n' % (w[5], r, p))
    C = sorted(C)
    C = [(b, r) for b, r in C if not any(b2 < b and (r - r2) % (1 << b2) == 0 for b2, r2 in C)]
    with open(outc, 'w') as f:
        f.write('# residue bits   (2-adic sieve classes of t)\n')
        for b, r in C: f.write('%d %d\n' % (r, b))
    mass = sum(2.0**-b for b, r in C)
    sys.stderr.write('%d classes, mass %.6f, depths %d..%d\n' % (len(C), mass, C[0][0], C[-1][0]))
rng = random.Random(seed)
with open(outp, 'w') as f:
    for _ in range(N):
        if C:
            x = rng.random() * mass
            for b, r in C:
                x -= 2.0**-b
                if x <= 0: break
            f.write('%d\n' % (r + (rng.getrandbits(64 - b) << b)))
        else: f.write('%d\n' % rng.getrandbits(64))
