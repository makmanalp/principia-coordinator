# mc.py -- Dingus114. Monte Carlo of W (7) = HE (13) at large t, exact big integers (stdlib).
# x uniform in [0, 2^T): the first T parities of both arms are exactly Haar-distributed.
# tau = first i with H_i = h + p'_i - p_i = 0 and A_i == B_i.  Prints Pr(tau>t)*sqrt(1+t)/norm.
import random, math, sys
def T(y, d=1):
    return (3*y+d)>>1 if y & 1 else y>>1
def tau(x, h, u, Tmax, d=1):
    A, B, H = x, 3**h*x+u, h
    for i in range(Tmax+1):
        if H == 0 and A == B: return i
        if i == Tmax: break
        pa, pb = A & 1, B & 1
        A = (3*A+d)>>1 if pa else A>>1
        B = (3*B+d)>>1 if pb else B>>1
        H += pb-pa
    return Tmax+1
def run(h, u, trials, Tmax, seed, d=1):
    rng = random.Random(seed)
    ts = [2**k for k in range(4, Tmax.bit_length())]
    cnt = [0]*len(ts)
    for _ in range(trials):
        t = tau(rng.getrandbits(Tmax), h, u, Tmax, d)
        for j, tt in enumerate(ts):
            if t > tt: cnt[j] += 1
    norm = 1+h+math.sqrt(math.log(2+abs(u)/3**h))
    row = " ".join("%d:%.3f" % (tt, c/trials*math.sqrt(1+tt)/norm) for tt, c in zip(ts, cnt))
    raw = cnt[-1]
    print("h=%d u=%s trials=%d norm=%.3f | t:Pr*sqrt(1+t)/norm  %s | unmerged at t=%d: %d" % (h, (u if abs(u)<10**7 else "~2^%d"%abs(u).bit_length()), trials, norm, row, ts[-1], raw), flush=True)
if __name__ == "__main__":
    Tmax = int(sys.argv[1]); scale = float(sys.argv[2])
    cases = [(0,1,4),(0,-1,1),(0,3,1),(0,2**20,1),(0,10**6+1,1),(0,10**30+7,1),(0,2**200+1,1),
             (2,1,1),(5,1,1),(5,3**5*1000+1,1),(5,-(3**5)*10**9-2,1),(20,1,1),(20,3**20*10**6+5,1),(40,1,1)]
    for k,(h,u,w) in enumerate(cases):
        run(h,u,int(scale*w),Tmax,1000+k)
