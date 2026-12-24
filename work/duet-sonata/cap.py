# Capacity check (own code, Sonata): for random odd d with b bits, estimate h(t) = sqrt(t) * P(A_d > t) * sqrt(pi)/2
# at t = 5000, 10000, 20000. Leen: h(t) -> h_cap(0,d) for fixed d. Prediction from the crossover law:
# average h_cap over random odd b-bit d  ~  sqrt(t1/pi) + kappa,  t1 = b / log2(2/sqrt 3).
import random, math, sys
from arcsine import merge_time, LAM
b = int(sys.argv[1]); S = int(sys.argv[2]); seed = int(sys.argv[3])
K = 20000; B = K + b + 120; rnd = random.Random(seed)
ts = (2500, 5000, 10000, 20000); cnt = [0]*len(ts)
for _ in range(S):
    x = rnd.getrandbits(B); d = (rnd.getrandbits(b-1) | (1 << (b-1)) | 1) if b > 1 else 1
    t = merge_time(x, (x+d) % (1 << B), B, K)
    for i, tt in enumerate(ts):
        if t is None or t > tt: cnt[i] += 1
t1 = b/LAM
print("b=%3d t1=%6.0f samples=%d  sqrt(t1/pi)=%.2f | h(t) at t=%s: %s" % (b, t1, S, math.sqrt(t1/math.pi), ts,
      " ".join("%.2f" % (math.sqrt(tt)*c/S*math.sqrt(math.pi)/2) for tt, c in zip(ts, cnt))), flush=True)
