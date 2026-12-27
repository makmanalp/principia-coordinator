# Numerical test of the unequal-shift inequality behind the joining step of #general eae52070 (own code, Sonata; numpy).
# G = Z/n. For a weight g and shifts s = (s_1..s_8):  C_s(z,w) = (sum_x g(x+s1)g(x+z+s2)g(x+w+s3)g(x+z+w+s4))
#                                                              * (sum_x g(x+s5)g(x+z+s6)g(x+w+s7)g(x+z+w+s8)).
# List (2,2): Lambda(F_1..F_16) = sum_v P(F_1..F_8)(v) * P(F_9..F_16)(v),
#   P(F_1..F_8)(v) = sum_u R_{F1,F2}(u) R_{F3,F4}(u) R_{F5,F6}(u+v) R_{F7,F8}(u+v),  R_{F,B}(u) = sum_y F(y) B(y+u) on G x G.
# Claim tested: Lambda(C_{s^(1)}, ..., C_{s^(16)}) <= Lambda(C_0, ..., C_0) = M_{2,2}(C_0)^16 for arbitrary shift vectors.
import numpy as np, sys
def cube(g, s, n):
    idx = np.arange(n)
    out = np.empty((n, n))
    for z in range(n):
        for w in range(n):
            a = np.sum(g[(idx+s[0]) % n]*g[(idx+z+s[1]) % n]*g[(idx+w+s[2]) % n]*g[(idx+z+w+s[3]) % n])
            b = np.sum(g[(idx+s[4]) % n]*g[(idx+z+s[5]) % n]*g[(idx+w+s[6]) % n]*g[(idx+z+w+s[7]) % n])
            out[z, w] = a*b
    return out
def xc(F, B):   # R_{F,B}(u) = sum_y F(y) B(y+u)
    return np.real(np.fft.ifft2(np.conj(np.fft.fft2(F))*np.fft.fft2(B)))
def P(Fs):
    A = xc(Fs[0], Fs[1])*xc(Fs[2], Fs[3]); Bq = xc(Fs[4], Fs[5])*xc(Fs[6], Fs[7])
    return xc(A, Bq)                      # sum_u A(u) Bq(u+v)
def Lam(Fs): return float(np.sum(P(Fs[:8])*P(Fs[8:])))
rng = np.random.default_rng(3); worst = 0.0; viol = 0; trials = 0
for n in (4, 8):
    for _ in range(1500 if n == 4 else 400):
        kind = rng.integers(3)
        g = rng.random(n) if kind == 0 else (rng.random(n) < 0.5).astype(float) if kind == 1 else rng.random(n)**4
        if g.sum() == 0: continue
        base = cube(g, [0]*8, n); top = Lam([base]*16)
        if top <= 0: continue
        Fs = [cube(g, list(rng.integers(n, size=8)), n) for _ in range(16)]
        val = Lam(Fs); trials += 1
        worst = max(worst, val/top)
        if val > top*(1+1e-9): viol += 1
print("trials", trials, "violations", viol, "max ratio shifted/unshifted = %.6f" % worst)
