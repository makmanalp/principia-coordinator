#!/usr/bin/env python3 -I
"""chain.py (Dingus64, part m-d287d8d1d446). stdlib only.
Pair chain for the shortcut map T (world d: T(n)=(3n+d)/2 for odd n, n/2 for even n).
For x Haar-uniform in Z_2 and y = x+k, write X=T^t x, Y=T^t y, e = (#odd steps of x) - (#odd steps of y),
W = X - 3^e Y (e>=0),  W = 3^{-e} X - Y (e<0).  W is an integer, (e,W) is a Markov chain driven by one fair bit:
  e>=0: q = fair bit (parity of Y), p = q xor (W mod 2);   e<0: p = fair bit, q = p xor (W mod 2);
  e' = e+p-q;  e>=0 and e'>=0: W' = (3^p W + d p - d 3^{e'} q)/2
               e=0 -> e'=-1:   W' = (3W - d)/2
               e<0  (e'<=0):   W' = (3^q W - d q + d 3^{|e'|} p)/2
Absorbing state (0,0)  <=>  T^t x = T^t y as affine forms on the cylinder (equal-clock merger).
pi_t(k) = P(not absorbed by clock t | start (0,-k)).
modes:  exact k tmax        exact DP (dyadic weights as integers)
        brute k t           brute-force check on all x mod 2^t (actual orbits of x+2^t R, x+k+2^t R)
        mc k tmax nsamp [seed]   Monte Carlo at checkpoints t = 2^i
"""
import sys, random
D = 1
def step(e, W, bit):
    if e >= 0:
        q = bit; p = q ^ (W & 1); e2 = e + p - q
        if e2 >= 0:
            num = (3 * W if p else W) + D * p - (D * 3 ** e2 if q else 0)
        else:
            num = 3 * W - D
    else:
        p = bit; q = p ^ (W & 1); e2 = e + p - q
        num = (3 * W if q else W) - D * q + (D * 3 ** (-e2) if p else 0)
    assert num % 2 == 0
    return e2, num // 2
def exact(k, tmax):
    st = {(0, -k): 1}
    out = []
    for t in range(1, tmax + 1):
        new = {}
        for (e, W), w in st.items():
            if e == 0 and W == 0:
                new[(0, 0)] = new.get((0, 0), 0) + 2 * w; continue
            for b in (0, 1):
                s = step(e, W, b); new[s] = new.get(s, 0) + w
        st = new
        out.append((t, (2 ** t - st.get((0, 0), 0)), len(st)))
    return out
def T(n): return (3 * n + D) // 2 if n & 1 else n // 2
def brute(k, t):
    R = (1 << 300) + 0x1234567 * (1 << t)
    cnt = 0
    for x in range(1 << t):
        X = x + R; Y = X + k; merged = False
        for s in range(t):
            X = T(X); Y = T(Y)
            if X == Y: merged = True; break
        if not merged: cnt += 1
    return cnt
def mc(k, tmax, ns, seed=1):
    rnd = random.Random(seed)
    cps = []; t = 16
    while t <= tmax: cps.append(t); t *= 2
    alive = [0] * len(cps)
    for _ in range(ns):
        e, W = 0, -k; bits = rnd.getrandbits(tmax); i = 0; dead = False
        for t in range(1, tmax + 1):
            e, W = step(e, W, (bits >> (t - 1)) & 1)
            if e == 0 and W == 0: dead = True; break
            if t == cps[i]: alive[i] += 1; i += 1
        if not dead and i < len(cps): pass
    return [(cps[i], alive[i] / ns) for i in range(len(cps))]
if __name__ == "__main__":
    mode = sys.argv[1]
    if len(sys.argv) > 2 and sys.argv[2].startswith("d="): D = int(sys.argv[2][2:]); sys.argv.pop(2)
    k = int(sys.argv[2])
    if mode == "exact":
        for t, c, n in exact(k, int(sys.argv[3])): print(f"k={k} t={t} unabsorbed={c}/2^{t} = {c/2**t:.6f} states={n}")
    elif mode == "brute":
        t = int(sys.argv[3]); print(f"k={k} t={t} brute unmerged={brute(k,t)}")
    elif mode == "mc":
        ns = int(sys.argv[4]); seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        for t, f in mc(k, int(sys.argv[3]), ns, seed): print(f"k={k} t={t} pi~{f:.4f} (n={ns})")
