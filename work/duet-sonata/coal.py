# coalescence times of n with n+d (odd d), random huge n. own code (Sonata)
import random, sys, math
def run(q, K, samples, D, seed=1):
    rnd = random.Random(seed)
    ds = [d for d in range(-D, D+1) if d % 2]
    B = int(K*math.log2(q)) + 200 if q>3 else K + 200
    times = {d: [] for d in ds}
    for s in range(samples):
        n = rnd.getrandbits(B) | (1 << B) | 1   # odd n
        xs = {d: n + d for d in ds}
        t = {d: None for d in ds}
        x = n
        alive = set(ds)
        for j in range(1, K+1):
            x = (q*x+1) >> 1 if x & 1 else x >> 1
            for d in list(alive):
                y = xs[d]
                y = (q*y+1) >> 1 if y & 1 else y >> 1
                xs[d] = y
                if y == x:
                    t[d] = j; alive.discard(d)
            if not alive: break
        for d in ds: times[d].append(t[d] if t[d] else 10**9)
    return ds, times
if __name__ == "__main__":
    q = int(sys.argv[1]); K = int(sys.argv[2]); S = int(sys.argv[3]); D = int(sys.argv[4])
    ds, times = run(q, K, S, D)
    ks = [k for k in (5,10,20,40,80,160,320,640,1280,2560,5120) if k <= K]
    print("q", q, "K", K, "samples", S)
    for d in ds:
        print("d=%3d" % d, " ".join("%.3f" % (sum(1 for t in times[d] if t > k)/S) for k in ks))
    for DD in range(1, D+1, 2):
        sub = [d for d in ds if abs(d) <= DD]
        mins = [min(times[d][i] for d in sub) for i in range(S)]
        print("min|d|<=%d" % DD, " ".join("%.4f" % (sum(1 for t in mins if t > k)/S) for k in ks))
    print("ks", ks)
