# Replay of the three-row table in #general 82e27a67 (own code, Sonata; uses numpy FFT for the two autocorrelations).
# L = sum_x t^{[last=4]} g(x)^-4 ; C(z,w) = (sum_x g(x)g(x+z)g(x+w)g(x+z+w))^2 on G x G, G = Z/2^B ;
# M22(C) = (sum_v R_{(R_C)^2}(v)^2)^(1/16) ; W = L^2 M22(C). Exact M22 (no section inequality), so W <= the note's cap.
import math, numpy as np
from importlib import import_module
trees = import_module("82e27a67_trees").trees
def ac2(A):
    f = np.fft.fft2(A); return np.real(np.fft.ifft2(f*np.conj(f)))
def Wval(leaves, b, t, s):
    d = len(b); Bj = [sum(b[:j]) for j in range(d)]; n = 1 << sum(b)
    g = np.zeros(n); L = 0.0
    for w in leaves:
        x = sum(3**(d-1-j) * (1 << Bj[j]) * w[j] for j in range(d)) % n
        gv = s if w[-1] == 4 else 1.0
        g[x] = gv; L += (t if w[-1] == 4 else 1.0) * gv**-4
    idx = np.arange(n)
    C = np.zeros((n, n))
    for z in range(n):
        gz = g * np.roll(g, -z)               # g(x) g(x+z)
        for w_ in range(n):
            C[z, w_] = np.dot(gz, np.roll(gz, -w_))**2
    R = ac2(C); RR = ac2(R*R)
    return L*L * float(np.sum(RR*RR))**(1/16)
rows = {"12": ((1, 2), .630, .912, .427, 8.932), "122": ((1, 2, 2), .427, .845, .630, 12.617), "1212": ((1, 2, 1, 2), .630, .912, .427, 16.612)}
for name, (b, t, s, fac, cap) in rows.items():
    un = trees(b, False); re = trees(b, True)
    wu = max(math.log2(Wval(l, b, t, s)) for l in un)
    wr = max(math.sqrt(Wval(l, b, t, s)) for l in re)
    print("row %-4s trees %d, %d | max log2 W unrestricted = %.4f (cap %.3f) | restricted: max sqrt(W)/2^(cap/2) = %.4f (factor %.3f)" % (name, len(un), len(re), wu, cap, wr / 2**(cap/2), fac), flush=True)
