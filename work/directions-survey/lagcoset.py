#!/usr/bin/env python3
"""Lag of the two arms S, 9S - d in world 3x+d, for arms coprime to d that fall into the same cycle.
Paper: n_k = n * 3^o * 2^(-k) mod d, so a meeting T^i(S) = T^j(9S - d) forces 2^(j-i) in <3> mod d.
Computed here: histogram of (phase of arm 2 - phase of arm 1) mod cycle length at one common clock."""
import sys, math, collections
sys.path.insert(0, '.')
from sweep import World, step, LINES
def order_in_quotient(d):
    d = abs(d)
    if d == 1: return 1
    H = set(); x = 1
    while x not in H: H.add(x); x = x*3 % d
    r = 1; y = 2 % d
    while y not in H: y = y*2 % d; r += 1
    return r
print("world | r = order of 2 in (Z/d)*/<3> | line | cycle (len) : pairs, histogram of lag mod len")
for d in (1,-1,5,-5,7,-7,11,-11,13,-13):
    W = World(3, d); r = order_in_quotient(d)
    for name, (S0, S1) in LINES.items():
        hist = collections.defaultdict(collections.Counter); bad = 0
        for t in range(3000):
            S = d*S0 + S1*t
            if S == 0 or math.gcd(S, abs(d)) != 1: continue
            a, b = S, 9*S - d
            ca, ka, _ = W.fate(a); cb, kb, _ = W.fate(b)
            if ca != cb: continue
            K = max(ka, kb); x, y = a, b
            for _ in range(K): x = step(x, 3, d); y = step(y, 3, d)
            # phases along the cycle starting from x
            l = W.length[ca]; z = x; lag = 0
            while z != y: z = step(z, 3, d); lag += 1
            hist[ca][lag % l] += 1
            if pow(2, lag, abs(d)) not in {pow(3, e, abs(d)) for e in range(abs(d))} and abs(d) > 1: bad += 1
        s = "; ".join(f"{c} ({W.length[c]}): {sum(h.values())}, {dict(sorted(h.items()))}" for c, h in sorted(hist.items(), key=lambda kv: abs(kv[0])))
        print(f"3x{d:+d} | {r} | {name} | {s} | violations of 2^lag in <3>: {bad}")
