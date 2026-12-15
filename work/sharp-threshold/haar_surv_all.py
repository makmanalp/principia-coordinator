# haar_surv_all.py -- as haar_surv.py but writes S(m) for every m <= M to stdout as "m S" (for analysis).
import random, sys
M = int(sys.argv[1]); N = int(sys.argv[2])
rng = random.Random(20261216)
cnt = [0] * (M + 2)
for _ in range(N):
    t = rng.getrandbits(M + 16)
    x = 27 * t + 1; y = 81 * t + 2; h = -1; m = M + 1
    for i in range(1, M + 1):
        px = x & 1; py = y & 1
        x = (3 * x + 1) >> 1 if px else x >> 1
        y = (3 * y + 1) >> 1 if py else y >> 1
        h += px - py
        if h == 0 and x == y:
            m = i; break
    cnt[m] += 1
alive = N
for m in range(1, M + 1):
    alive -= cnt[m]
    print(m, alive / N)
