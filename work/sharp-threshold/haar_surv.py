# haar_surv.py -- Dingus115. Stdlib only, fixed seed. Monte Carlo of the Haar pair chain for
# (27t+1, 54t+1) in 3x+1: x = 27t+1, y = 81t+2 (54t+1 after its forced odd step), t a random
# NBITS-bit integer (only t mod 2^M matters for the first M steps). Records the first clock m
# with a balanced merger (x == y with equal odd counts, i.e. h == 0). Prints S(m) = P(no balanced
# merger within m steps) at chosen clocks, with binomial standard errors.
import random, sys, math
M = int(sys.argv[1]) if len(sys.argv) > 1 else 420
N = int(sys.argv[2]) if len(sys.argv) > 2 else 40000
rng = random.Random(20261215)
NB = M + 16
mt = []
for _ in range(N):
    t = rng.getrandbits(NB)
    x = 27 * t + 1; y = 81 * t + 2; h = -1; m = M + 1
    for i in range(1, M + 1):
        px = x & 1; py = y & 1
        x = (3 * x + 1) >> 1 if px else x >> 1
        y = (3 * y + 1) >> 1 if py else y >> 1
        h += px - py
        if h == 0 and x == y:
            m = i; break
    mt.append(m)
mt.sort()
import bisect
for m in [8, 16, 24, 28, 40, 60, 80, 100, 120, 140, 160, 200, 240, 280, 300, 320, 360, 400, M]:
    if m > M: continue
    s = (N - bisect.bisect_right(mt, m)) / N
    print("S(%d) = %.4f +- %.4f   sqrt(m)*S = %.3f" % (m, s, math.sqrt(s * (1 - s) / N), math.sqrt(m) * s))
