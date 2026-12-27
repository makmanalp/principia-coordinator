# Independent replay of the numbers in E. Hou's eight-piece estimate (#general 6ccd07ee). Own code (Sonata), floating point.
import math, numpy as np
th = math.log2(3); q = 1 - 1/th
def weights(probs, s0):
    L = len(probs); n = 1 << L
    x = np.arange(n, dtype=np.int64); st = np.full(n, s0, dtype=np.int64); val = np.ones(n)
    for j in range(L):
        odd = (x & 1) == 1
        pe = np.where(st == 0, probs[j][0], probs[j][1])
        val *= 2*np.where(odd, 1 - pe, pe)
        st = np.where(odd, 0, 1 - st); x = np.where(odd, 3*(x >> 1) + 2, x >> 1)
    return val
def u2(g):
    n = len(g); F = np.fft.fft(g); return float((np.abs(F)**4).sum())/n**4
def u4(g):          # ||g||_{U^4}^16
    n = len(g); idx = np.arange(n); tot = 0.0
    for a in range(n):
        ga = g*g[(idx+a) % n]
        G = ga[None, :]*ga[(idx[None, :] + idx[:, None]) % n]          # row b: ga(x) ga(x+b)
        F = np.fft.fft(G, axis=1); tot += float((np.abs(F)**4).sum())/n**4
    return tot/n**2
AB = [(0.314, 0.544)]*12; RES = [(0.401, 0.530)]*10
mB = [u2(weights(AB, s)) for s in (0, 1)]; print("order 2, length 12, (.314,.544): fourth moments %.6f %.6f (cap 1.051)" % tuple(mB), flush=True)
mR = [u4(weights(RES, s)) for s in (0, 1)]; print("order 4, length 10, (.401,.530): sixteenth moments %.6f %.6f (cap 1.820)" % tuple(mR), flush=True)
def a(pr): return [math.log2(2*pr[0]), math.log2(2*(1-pr[0])), math.log2(2*pr[1]), math.log2(2*(1-pr[1]))]
def prices(e, t):
    tau = (e-t, 1-2*e+2*t, t, e-2*t)
    cA = sum(tau[i]*a(AB[0])[i] for i in range(4))
    cB = cA - math.log2(1.051)/(12*4)
    cR = sum(tau[i]*a(RES[0])[i] for i in range(4)) - math.log2(1.820)/(10*16)
    return cA, cB, cR
eps = 1e-5
for e in (q, q + 3*eps/th):
    cA, cB, cR = prices(e, .130)
    print("e = %.7f, t = .130: c_A %.6f (stated .078982)  c_B %.6f (stated .077487)  c_R %.6f (stated .055701)  saving %.6f, minus 15 eps %.6f" % (e, cA, cB, cR, (cA+cB+4*cR)/3, (cA+cB+4*cR)/3 - 15*eps))
d = 1e-5; c0 = prices(q, .130)
se = [(prices(q+d, .130)[i]-c0[i])/d for i in range(3)]
print("slope in e of (c_A + c_B + 4 c_R)/3: %.4f ; growth cost at e - q = 3 eps/log2(3): %.3f eps" % ((se[0]+se[1]+4*se[2])/3, -(se[0]+se[1]+4*se[2])/3*3/th))
