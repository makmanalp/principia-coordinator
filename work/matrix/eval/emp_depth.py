# merge-share depth profile: first synchronous merge step of (x, x+1), x uniform below 10^30
import random, sys
sys.path.insert(0, '.')
from principia.controls import registry
random.seed(168)
N, S, K = 10**30, 4000, 256
marks = [8, 16, 32, 64, 128, 256]
for cid in ['collatz', 'w-1', '5x+1', 'ouroboros', 'planted3', 'matthews']:
    w = registry.get(cid).world
    for (o, tag) in [(1, 'u1'), (5, 'u5')]:
        first = []
        for _ in range(S):
            x = random.randrange(1, N)
            a, b = x, x + o
            f = None
            for j in range(1, K + 1):
                a, b = w.step(a), w.step(b)
                if a == b:
                    f = j
                    break
            first.append(f)
        print(cid, tag, ' '.join('k%d=%.3f' % (m, sum(1 for f in first if f and f <= m) / S) for m in marks), flush=True)
