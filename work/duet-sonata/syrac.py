# Exact characteristic function of Tao's Syracuse variable on Z/3^n, at all units xi. own code (Sonata)
# Syrac_n = 2^{-a}(1 + 3 Syrac_{n-1}) mod 3^n, a ~ Geom(1/2) on {1,2,...}.
# chi_n(xi) = E e(xi*Syrac_n/3^n). Index units as xi_t = 2^{-t} mod 3^n, t mod P_n = 2*3^(n-1).
# Then c_n(t) = (psi(t+1) + c_n(t+1))/2 with psi(s) = e(xi_s/3^n) * c_{n-1}(s mod P_{n-1}).
import math, sys
from array import array
NMAX = int(sys.argv[1])
cre = array('d', [1.0]); cim = array('d', [0.0])   # level 0: trivial group, P_0 := 1
Pprev = 1
for n in range(1, NMAX+1):
    M = 3**n; P = 2*3**(n-1); inv2 = (M+1)//2
    tw = 2*math.pi/M
    # psi(s) for s = 0..P-1 ; xi_s = inv2^s mod M
    pre = array('d', bytes(8*P)); pim = array('d', bytes(8*P))
    xi = 1
    cos = math.cos; sin = math.sin
    j = 0
    for s in range(P):
        a = tw*xi; cr = cos(a); ci = sin(a)
        r = cre[j]; i = cim[j]
        pre[s] = cr*r - ci*i; pim[s] = cr*i + ci*r
        xi = xi*inv2 % M
        j += 1
        if j == Pprev: j = 0
    # c(t) = sum_{a>=1} 2^-a psi(t+a); start at t = P-1 by direct sum, then go down
    sr = si = 0.0; w = 0.5
    for a in range(1, min(P, 200)*1 + 1 if P >= 200 else 400):
        k = (P-1+a) % P
        sr += w*pre[k]; si += w*pim[k]; w *= 0.5
        if w < 1e-40: break
    if P < 200:  # exact periodic geometric sum for tiny P
        sr = si = 0.0
        for k0 in range(P):
            wk = 0.0
            # weights of all a ≡ k0+1 (mod P) -> index (P-1+a)%P = k0
            a0 = k0+1
            wk = (0.5**a0)/(1-0.5**P)
            sr += wk*pre[k0]; si += wk*pim[k0]
    nre = array('d', bytes(8*P)); nim = array('d', bytes(8*P))
    nre[P-1] = sr; nim[P-1] = si
    for t in range(P-2, -1, -1):
        sr = 0.5*(pre[t+1] + sr); si = 0.5*(pim[t+1] + si)
        nre[t] = sr; nim[t] = si
    best = 0.0; bt = 0; s2 = 0.0
    for t in range(P):
        m2 = nre[t]*nre[t] + nim[t]*nim[t]
        s2 += m2
        if m2 > best: best = m2; bt = t
    mx = math.sqrt(best); rms = math.sqrt(s2/P)
    xi_b = pow(inv2, bt, M); xs = xi_b if xi_b < M/2 else xi_b - M
    print("n=%2d  max|chi|=%.6e  -log3(max)/n=%.4f  rms=%.4e  -log3(rms)/n=%.4f  argmax xi=%d (xi/3^n=%.6f)" % (
        n, mx, -math.log(mx)/math.log(3)/n, rms, -math.log(rms)/math.log(3)/n, xs, xs/M), flush=True)
    cre, cim, Pprev = nre, nim, P
