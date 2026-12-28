# Phase-aligned test of (1) of n-56c91e1a9f at H = 2 * 3^b (so b = log_3(H/2) exactly), and a simulation of lambda = E_Q(1 - B_inf).
import math, random, sys
import numpy as np
src = open("56c91e1a9f_early_exits.py").read().split("x, ej, ei = exits(100)")[0]
exec(src)
gam = (4/3)*(2*math.log2(1.5) - 2/3)
def mfun(arr): return np.floor(2*np.log2(arr.astype(np.float64)) + 1e-12)
print("H = 2*3^b: b, H S1 (filter A), increment, H S2 (filter A), increment, increment ratio S2/S1 (gamma = %.5f) | filter B: H S1, H S2" % gam)
p1 = p2 = None
for b in range(6, 16):
    H = 2*3**b; x, ej, ei = exits(H); xf = x.astype(np.float64); y = (3*xf + 1)/2
    w = 3*(xf/y)**2*mfun(y) - (4/3)*(mfun(x) + 2/3)
    A = (ej > 0) & (ej <= b); B = (ei > 0) & (ei <= np.floor(np.log2(xf) + 1e-12))
    S1 = float(H*np.sum(1/xf[A]**2)); S2 = float(H*np.sum(w[A]/xf[A]**2)); T1 = float(H*np.sum(1/xf[B]**2)); T2 = float(H*np.sum(w[B]/xf[B]**2))
    print("%2d  %.5f %s  %.5f %s %s | %.5f %.5f" % (b, S1, "%.5f" % (S1 - p1) if p1 else "   -   ", S2, "%.5f" % (S2 - p2) if p2 else "   -   ", "%.4f" % ((S2 - p2)/(S1 - p1)) if p1 else "  -  ", T1, T2), flush=True)
    p1, p2 = S1, S2
# lambda = E_Q(1 - B_inf), B_inf = min(1, max_{s >= 1} 2^s / 3^{J_s}) under iid bits of bias 3/4
rng = random.Random(11); N = 400000; tot = 0.0; l32 = math.log(3)/math.log(2)
for _ in range(N):
    best = -1e9; g = 0.0
    for s in range(1, 400):
        g += 1.0 - (l32 if rng.random() < .75 else 0.0)      # log2 of 2^s / 3^{J_s}
        if g > best: best = g
        if g < best - 40: break
    tot += 1 - min(1.0, 2.0**best)
lam = tot/N
print("Monte Carlo lambda = %.5f +- %.5f (400000 samples) ; 2 lambda = %.5f ; value implied by the note's 0.04606774529: 0.108814" % (lam, 1.0/math.sqrt(N)*0.3, 2*lam))
