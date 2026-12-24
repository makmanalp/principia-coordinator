# Crossover law for balanced coalescence of x and x+d with large d (own code, Sonata).
# Prediction: with t1 = log2|d| / log2(2/sqrt 3), P(T > s*t1) -> (2/pi) asin(1/sqrt s) for s >= 1, and T >= ~t1.
# 2-adic x held mod 2^B; merge test T^n x == T^n (x+d) mod 2^(B-n) with >= 100 spare bits (cylinder merge).
import random, math, sys
LAM = math.log2(2/math.sqrt(3))            # 0.2075187
def Tstep(x): return (3*x+1) >> 1 if x & 1 else x >> 1
def merge_time(x, y, B, K):
    for n in range(K+1):
        m = (1 << (B-n)) - 1
        if (x & m) == (y & m): return n
        mm = (1 << (B-n-1)) - 1
        x = Tstep(x) & mm; y = Tstep(y) & mm
    return None
def run(b, S, smax, seed):
    rnd = random.Random(seed)
    t1 = b / LAM; K = int(smax*t1) + 1; B = K + b + 120
    ss = [0.5, 0.8, 1.0, 1.25, 1.5, 2, 3, 4, 6, 9, 12, 16]; ss = [s for s in ss if s <= smax]
    cnt = [0]*len(ss)
    for _ in range(S):
        x = rnd.getrandbits(B)
        d = rnd.getrandbits(b-1) | (1 << (b-1)) | 1       # odd, exactly b bits
        if rnd.random() < 0.5: d = -d
        t = merge_time(x, (x+d) % (1 << B), B, K)
        for i, s in enumerate(ss):
            if t is None or t > s*t1: cnt[i] += 1
    print("b=%d t1=%.0f samples=%d" % (b, t1, S))
    print("   s      :", " ".join("%6.2f" % s for s in ss))
    print("   P(T>s t1):", " ".join("%6.3f" % (c/S) for c in cnt))
    print("   arcsine  :", " ".join("%6.3f" % (1.0 if s <= 1 else 2/math.pi*math.asin(1/math.sqrt(s))) for s in ss), flush=True)
if __name__ == "__main__":
    b = int(sys.argv[1]); S = int(sys.argv[2]); smax = float(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    run(b, S, smax, seed)

