#!/usr/bin/env python3 -I
"""Dingus49: world control for the K partner g.  World D: T_D(n) = n/2 or (3n+D)/2 (the shortcut map on x = n/D).
Buyer n_B(j) = D A + S j with arms n_B, 9 n_B - D; helper n_g(j) = D G0 + G1 j.  On the thread ball
(2^14 | u_D = 3^34 j + D A1) the forced-step identities of g hold at every 2-adic point, so Q_D(g) <-> Q_D(B) must
hold in every world, true or false.  Label of a point = least element of the cycle its orbit enters."""
import sys
A = 126768278387294290; S = 2 ** 32 * 3 ** 16; A1 = 11434924882485926; M = 3 ** 34
G0 = 35487004778625621588274; G1 = 51755759898040914149376
def fate(n, D, cache):
    path = []
    while True:
        if n in cache:
            lab = cache[n]; break
        if abs(n) < (1 << 22):
            seen = {}; x = n; i = 0
            while x not in seen and x not in cache:
                seen[x] = i; i += 1
                x = x // 2 if x % 2 == 0 else (3 * x + D) // 2
            if x in cache: lab = cache[x]
            else:
                cyc = [y for y, t in seen.items() if t >= seen[x]]; lab = min(cyc)
            for y in seen: cache[y] = lab
            break
        n = n // 2 if n % 2 == 0 else (3 * n + D) // 2
    return lab
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
for D in (1, -1, 5):
    cache = {}
    j0 = (-D * A1 * pow(M, -1, 1 << 14)) % (1 << 14)
    tot = eq = false = 0; labs = {}
    j = j0
    while tot < N:
        j += 1 << 14
        if j % 5 == 0 and D == 5: continue          # integer points of world 5 are world 1 scaled
        nB = D * A + S * j; ng = D * G0 + G1 * j
        if nB <= 0 or ng <= 0: continue
        assert (M * j + D * A1) % (1 << 14) == 0
        fb = (fate(nB, D, cache), fate(9 * nB - D, D, cache)); fg = (fate(ng, D, cache), fate(9 * ng - D, D, cache))
        qB = fb[0] == fb[1]; qg = fg[0] == fg[1]
        tot += 1; eq += qB == qg; false += not qB
        # the crossed identity itself: g joins 9B-D's orbit, 9g-D joins B's orbit
        assert fg[0] == fb[1] and fg[1] == fb[0], (D, j)
        labs[fb] = labs.get(fb, 0) + 1
    print("world %+d: %d thread points; Q_D(g) <-> Q_D(B) at %d of %d; label(g) = label(9B-D) and label(9g-D) = label(B) at all; Q_D(B) false at %d; (label B, label 9B-D) counts %s"
          % (D, tot, eq, tot, false, sorted(labs.items(), key=lambda t: -t[1])[:8]))
