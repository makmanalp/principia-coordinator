#!/usr/bin/env python3
"""Dingus134: the upper arm on cells h >= 77. Pair chain driven by the letters of the upper arm. Python stdlib.

z = x_0 = 3^E w - 1 (upper arm at its peak, E = h+2), y = x_delta = 3^(E-delta) w - 1 (peak of sibling delta).
State (a, b, c) means 3^a z = 3^b y + c at equal clocks; start (0, delta, 3^delta - 1); absorbed at (0, 0, 0).
The letters of z are i.i.d. fair bits under Haar measure on w (Terras); the letter of y is (letter of z) xor (c odd).
One sample = L letters of z; every delta in DELTAS runs on the same letters (the union over siblings is then exact).
Recorded per sample: absorption time per delta; the path g_t = j_t*log2(3) - t (bits of z relative to its peak) through
first-passage times fp[m] = first t with g_t <= -m.
  modes:  chain.py verify            -- chain vs direct iteration of the two integers
          chain.py mc N L SEED OUT   -- Monte Carlo, writes OUT (json lines)
"""
import sys, random, math, json
LOG3 = math.log2(3)
P3 = [3 ** i for i in range(4000)]
DELTAS = list(range(21, 33))
MAXLEV = 700
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def stepc(a, b, c, pz):
    if c & 1 == 0:
        if pz == 0: return a, b, c >> 1
        return a, b, (3 * c + P3[a] - P3[b]) >> 1
    if pz == 0:                      # z even, y odd
        if b >= 1: return a, b - 1, (c - P3[b - 1]) >> 1
        return a + 1, 0, (3 * c - 1) >> 1
    if a >= 1: return a - 1, b, (c + P3[a - 1]) >> 1
    return 0, b + 1, (3 * c + 1) >> 1

def verify():
    rng = random.Random(7); bad = 0; tot = 0; joins = 0
    for trial in range(300):
        d = rng.choice([1, 2, 3, 5, 8, 21, 24])
        u = rng.getrandbits(700) | 1 | (1 << 700)
        z = 3 ** d * u - 1; y = u - 1; a, b, c = 0, d, 3 ** d - 1
        for t in range(600):
            tot += 1
            if P3[a] * z != P3[b] * y + c: bad += 1
            if (a, b, c) == (0, 0, 0):
                if z != y: bad += 1
                joins += 1; break
            if z == y and (a, b, c) != (0, 0, 0): bad += 1
            a, b, c = stepc(a, b, c, z & 1); z = T(z); y = T(y)
    print("verify: %d state checks, %d absorbed, %d mismatches" % (tot, joins, bad))

def mc(N, L, seed, out):
    rng = random.Random(seed)
    with open(out, 'w') as f:
        for _ in range(N):
            bits = rng.getrandbits(L)
            st = {d: (0, d, P3[d] - 1) for d in DELTAS}; absorbed = {}
            moves = 0; j = 0; fp = []; nxt = 1      # fp[m-1] = first t with g_t <= -m
            for t in range(1, L + 1):
                pz = (bits >> (t - 1)) & 1
                for d in list(st):
                    a, b, c = st[d]
                    if d == 21 and c & 1: moves += 1
                    a, b, c = stepc(a, b, c, pz)
                    if a == 0 and b == 0 and c == 0: absorbed[d] = t; del st[d]
                    else: st[d] = (a, b, c)
                j += pz
                g = j * LOG3 - t
                while nxt <= MAXLEV and g <= -nxt: fp.append(t); nxt += 1
            f.write(json.dumps({"abs": absorbed, "fp": fp, "mv": moves, "end": {d: st[d][1] - st[d][0] for d in st}}) + "\n")

if __name__ == "__main__":
    if sys.argv[1] == "verify": verify()
    else: mc(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
