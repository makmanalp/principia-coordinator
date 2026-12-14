# empirical synchronous merge share: P(T^j(x+o1) == T^j(x+o2) for some j <= k), x uniform in [1, N]
import random, sys
sys.path.insert(0, '.')
from principia.controls import registry
random.seed(168)
k, N, S = 16, 10**12, 20000
def share(w, o1, o2, c=0, s=1):
    hit = 0
    for _ in range(S):
        x = c + s * random.randrange(1, N)
        a, b = x + o1, x + o2
        for j in range(k):
            a, b = w.step(a), w.step(b)
            if a == b:
                hit += 1
                break
    return hit / S
for cid in ['collatz', 'w-1', '5x+1', 'ouroboros', 'matthews', 'planted3', 'planted3pow', 'plant5']:
    w = registry.get(cid).world
    out = [cid]
    for (o1, o2, c, s, tag) in [(0, 1, 0, 1, 'u1'), (0, 2, 0, 1, 'u2'), (0, 3, 0, 1, 'u3'), (0, 5, 0, 1, 'u5'), (1, 2, 0, 729, 'J_a6'), (1, 2, 0, 1, 'J_a0')]:
        out.append('%s=%.4f' % (tag, share(w, o1, o2, c, s)))
    print(' '.join(out), flush=True)
