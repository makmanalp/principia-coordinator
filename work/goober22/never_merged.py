"""Share of H1 parents B = 82+576q (q uniform with `bits` bits) whose arms B, 9B-1 NEVER merge at a common clock.
Exact: run both orbits until both are in {1,2}; from then on they agree iff they are in phase."""
import random, sys
random.seed(7)
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
for bits in (40, 80, 160, 320, 640):
    NS = 4000; never = 0; before = 0
    for _ in range(NS):
        B = 82 + 576 * (random.getrandbits(bits) | (1 << (bits - 1)))
        x, y = B, 9 * B - 1; merged = False
        while not (x <= 2 and y <= 2):
            if x == y: merged = True; break
            x, y = T(x), T(y)
        if merged: before += 1
        elif x != y: never += 1
    print('q bits %4d: merged before the cycle %.3f, merged only in the cycle %.3f, never merged %.3f' % (bits, before / NS, 1 - before / NS - never / NS, never / NS), flush=True)
