#!/usr/bin/env python3
"""Probe of the one-count input (supporting note (6), used in §4 of n-94f0448673):
x uniform on an interval of length 2^(d k/2 + k^(3/4)) at an arbitrary location; law of p_k(floor x)
(odd steps among the first k shortcuts) against Bin(k,1/2).  Sampled, seeded; reports total variation
and the same statistic for N genuine binomial draws (the sampling floor)."""
import sys, random, math
K = 16; MASK = (1 << K) - 1
cnt = [0] * (1 << K); res = [0] * (1 << K)
for r in range(1 << K):
    x = r; c = 0
    for _ in range(K):
        if x & 1: x = (3 * x + 1) >> 1; c += 1
        else: x >>= 1
    cnt[r] = c; res[r] = x
p3 = [3 ** i for i in range(K + 1)]
def pk(x, k):
    c = 0
    for _ in range(k // K):
        r = x & MASK; c += cnt[r]; x = p3[cnt[r]] * (x >> K) + res[r]
    return c
d = math.log2(4 / 3)
rng = random.Random(3)
def tv(hist, k, N):
    return 0.5 * sum(abs(hist.get(p, 0) / N - math.comb(k, p) / 2 ** k) for p in range(k + 1))
for k, N in ((256, 100000), (1024, 100000), (4096, 30000)):
    for extra in (k ** 0.75, 0.0):
        bits = int(d * k / 2 + extra) + 1
        out = []
        for loc in range(3):
            base = rng.getrandbits(k + 80) | (1 << (k + 80))
            hist = {}
            for _ in range(N):
                p = pk(base + rng.getrandbits(bits), k); hist[p] = hist.get(p, 0) + 1
            out.append(tv(hist, k, N))
        hist = {}
        for _ in range(N):
            p = bin(rng.getrandbits(k)).count('1'); hist[p] = hist.get(p, 0) + 1
        print(f"k={k} interval 2^{bits} (extra {extra:.0f} bits) N={N}: TV at 3 locations "
              + " ".join(f"{t:.4f}" for t in out) + f" | binomial sampling floor {tv(hist,k,N):.4f}")
        sys.stdout.flush()
