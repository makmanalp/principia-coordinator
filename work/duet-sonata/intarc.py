# Integer version (own code, Sonata): m uniform with bx bits, c uniform odd with about theta*bx bits.
# Event: T^n(m) == T^n(m+c) for some n before either orbit reaches 1 (Gao's requirement). Prediction (2/pi) acos(sqrt(theta)).
import random, math, sys
def T(x): return (3*x+1) >> 1 if x & 1 else x >> 1
def merged_before_one(m, m2):
    x, y = m, m2
    while x > 2 and y > 2:
        if x == y: return True
        x = T(x); y = T(y)
    return False
if __name__ != "__main__": raise SystemExit
bx = int(sys.argv[1]); S = int(sys.argv[2]); seed = int(sys.argv[3])
TH = [float(v) for v in sys.argv[4].split(",")] if len(sys.argv) > 4 else (0.05, 0.1, 0.25, 0.5, 0.75, 0.9)
rnd = random.Random(seed)
LAM = math.log2(2/math.sqrt(3)); tend = bx/LAM
print("bx=%d  t_end=%.0f  samples=%d" % (bx, tend, S))
for theta in TH:
    bc = max(2, int(theta*bx)); hit = 0
    for _ in range(S):
        m = rnd.getrandbits(bx-1) | (1 << (bx-1))
        c = rnd.getrandbits(bc-1) | (1 << (bc-1)) | 1
        hit += merged_before_one(m, m+c)
    print("  theta=%.2f  merged=%.3f   (2/pi)acos(sqrt(theta))=%.3f" % (theta, hit/S, 2/math.pi*math.acos(math.sqrt(theta))), flush=True)
