# Same test as arcsine.py but with a choice of offset family (own code, Sonata):
#   kind=odd : random odd d with b bits ;  kind=pow2 : d = 2^(b-1) (frozen level walk for b-1 steps).
import random, math, sys
from arcsine import merge_time, LAM
b = int(sys.argv[1]); S = int(sys.argv[2]); smax = float(sys.argv[3]); seed = int(sys.argv[4]); kind = sys.argv[5]
rnd = random.Random(seed)
t1 = b / LAM; K = int(smax*t1) + 1; B = K + b + 120
ss = [s for s in (1.0, 1.25, 1.5, 2, 3, 4, 6, 9) if s <= smax]; cnt = [0]*len(ss)
for _ in range(S):
    x = rnd.getrandbits(B)
    d = (rnd.getrandbits(b-1) | (1 << (b-1)) | 1) if kind == "odd" else (1 << (b-1))
    t = merge_time(x, (x+d) % (1 << B), B, K)
    for i, s in enumerate(ss):
        if t is None or t > s*t1: cnt[i] += 1
print("kind=%s b=%d t1=%.0f samples=%d" % (kind, b, t1, S))
print("   s        :", " ".join("%6.2f" % s for s in ss))
print("   P(T>s t1):", " ".join("%6.3f" % (c/S) for c in cnt))
