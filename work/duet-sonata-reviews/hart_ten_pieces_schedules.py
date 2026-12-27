# Replay of §24 (fixed schedules) of Hart's ten-piece paper: own code (Sonata), floating point.
import math, numpy as np
th = math.log2(3); q = 1 - 1/th; t = 1/8; e = q
pi = (1 - e + t, e - t); p = ((e - t)/(1 - e + t), t/(e - t))
H2 = lambda x: -x*math.log2(x) - (1-x)*math.log2(1-x)
Delta = 1 - sum(pi[s]*H2(p[s]) for s in (0, 1))
def weights(probs, s0, pot):
    L = len(probs); n = 1 << L; out = np.empty(n)
    for x in range(n):
        y, st, val = x, s0, 1.0
        for j in range(L):
            pe = probs[j][st]
            if y & 1: val *= 2*(1 - pe); st = 0; y = 3*(y >> 1) + 2
            else: val *= 2*pe; st = 1 - st; y >>= 1
        out[x] = val * pot[st]/pot[s0]
    return out
def gowers(g, d):          # ||g||_{U^d}^{2^d} for d = 2, 3
    n = len(g)
    if d == 2:
        F = np.fft.fft(g); return float((np.abs(F)**4).sum())/n**4
    tot = 0.0; idx = np.arange(n)
    for h in range(n):
        F = np.fft.fft(g*g[(idx+h) % n]); tot += float((np.abs(F)**4).sum())/n**4
    return tot/n
Bp = [(0.323, 0.512)]*12
Cp = [(x/1000, y/1000) for x, y in ((382, 511), (368, 512), (360, 505), (356, 511), (350, 510), (345, 510), (340, 511), (337, 512), (333, 512), (332, 512))]
out = []
for name, probs, d, pot, caps in (("B", Bp, 2, (1.0, 1.0), (1.05, 1.04)), ("C", Cp, 3, (1.0, 0.992), (1.19, 1.22))):
    moms = [gowers(weights(probs, s, pot), d) for s in (0, 1)]
    L = len(probs)
    price = 1 + sum(pi[s]*(p[s]*math.log2(probs[j][s]) + (1-p[s])*math.log2(1-probs[j][s])) for s in (0, 1) for j in range(L))/L - sum(pi[s]*math.log2(caps[s]) for s in (0, 1))/(L*2**d)
    out.append(price)
    print(name, "moments %.10f %.10f caps" % tuple(moms), caps, " price with the caps %.7f" % price)
K56 = 0.038443466
print("S = %.6f (claimed < .11897); c_R needed for 1/8: %.6f (claimed .042973)" % ((Delta + out[0] + out[1] + 4*K56)/3, (0.375 - Delta - out[0] - out[1])/4))
