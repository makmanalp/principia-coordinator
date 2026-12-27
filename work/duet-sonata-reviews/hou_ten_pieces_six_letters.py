# Independent replay of the certificate in E. Hou's ten-piece six-letter estimate (#general 36df7a0d).
# Own code (Sonata), floating point. Reads the message text only for the numbers of the table.
import sys, math, re
import numpy as np
txt = open(sys.argv[1]).read()
post = txt.split("36df7a0d1c0f441b83b06849bd01ff4c erichou")[1].split("=====")[0]
tab = [int(x) for x in re.findall(r"```\n(.*?)```", post, re.S)[0].split()]
assert len(tab) == 132
f = [np.array(tab[:64])/1000, np.array(tab[64:128])/1000]; z = [x/1000 for x in tab[128:]]
th = math.log2(3); q = 1 - 1/th
def T(x): return x >> 1 if x % 2 == 0 else 3*(x >> 1) + 2
def word(x, k):
    w = []
    for _ in range(k): w.append(x & 1); x = T(x)
    return w
# U^5 norm to the 32nd power on Z/64
def u5(g):
    n = len(g); idx = np.arange(n); tot = 0.0
    for a in range(n):
        ga = g*g[(idx+a) % n]
        for b in range(n):
            gb = ga*ga[(idx+b) % n]
            for c in range(n):
                gc = gb*gb[(idx+c) % n]
                F = np.fft.fft(gc); tot += float((np.abs(F)**4).sum())/n**4
    return tot/n**3
Mom = [u5(2.0**f[s]) for s in (0, 1)]
print("U^5 32nd moments: %.6f %.6f (caps 2.145, 4.365)" % tuple(Mom))
# matrix on (state, five letters)
res = {tuple(word(x, 6)): x for x in range(64)}
assert len(res) == 64
M = np.zeros((64, 64)); enc = lambda s, L: s*32 + sum(l << i for i, l in enumerate(L))
for s in (0, 1):
    for bits in range(32):
        L = [(bits >> i) & 1 for i in range(5)]
        j = (1 if s == 0 else 3) if L[0] == 1 else (0 if s == 0 else 2)
        s2 = 0 if L[0] == 1 else 1 - s
        for nxt in (0, 1):
            x = res[tuple(L + [nxt])]
            M[enc(s, L), enc(s2, L[1:] + [nxt])] += 2.0**(z[j] - 4*f[s][x]/6)/2
v20 = np.linalg.matrix_power(M, 20) @ np.ones(64)
r = (M @ v20)/v20
print("matrix: max of M^21 1 / M^20 1 = %.6f (claimed <= .99612); spectral radius %.6f" % (float(r.max()), float(max(abs(np.linalg.eigvals(M))))))
# combined price as an affine function of (e, t)
capR = (2.145, 4.365); capB = (1.05, 1.04); capC = (1.19, 1.22)
Bp = [(0.323, 0.512)]*12
Cp = [(x/1000, y/1000) for x, y in ((382, 511), (368, 512), (360, 505), (356, 511), (350, 510), (345, 510), (340, 511), (337, 512), (333, 512), (332, 512))]
def avg(probs): return [float(np.mean([math.log2(2*v) for v in col])) for col in ([p[0] for p in probs], [1-p[0] for p in probs], [p[1] for p in probs], [1-p[1] for p in probs])]
aB, aC = avg(Bp), avg(Cp)
def price(e, t):
    tau = (e-t, 1-2*e+2*t, t, e-2*t); pi = (1-e+t, e-t)
    A_R = sum(tau[i]*z[i] for i in range(4)) - math.log2(.99612) - 4*sum(pi[s]*math.log2(capR[s]) for s in (0, 1))/192
    B = sum(tau[i]*aB[i] for i in range(4)) - sum(pi[s]*math.log2(capB[s]) for s in (0, 1))/(12*4)
    C = sum(tau[i]*aC[i] for i in range(4)) - sum(pi[s]*math.log2(capC[s]) for s in (0, 1))/(10*8)
    return A_R + B + C, A_R, B, C
p0 = price(q, 1/8); d = 1e-4
print("combined price at (q, 1/8): %.6f (claimed .353859)  [A + 4R: %.6f, B: %.6f, C: %.6f]" % p0)
print("t slope %.6f (claimed 7.029365)   (q - e) slope %.6f (claimed 6.712922)" % ((price(q, 1/8+d)[0]-p0[0])/d, (price(q-d, 1/8)[0]-p0[0])/d))
eps = 1e-5
for t in (1/8, .1282):
    print("saving at t = %.4f: (price - .000003)/3 - 15 eps = %.6f" % (t, (p0[0] - .000003 + 7.029365*(t-1/8))/3 - 15*eps))
print("check of the 15 eps: growth 6.712922*3 eps/log2(3)/3 = %.3f eps, list losses 66/8 = %.3f eps, total %.3f eps" % (6.712922/th, 66/8, 6.712922/th + 66/8))
