#!/usr/bin/env python3
"""Constants in n-94f0448673: the bracket 2Phi(2 d^{3/2})-1, the limit L_{rho,z}(x) of (20) by direct
quadrature and by a coalescing-walk simulation, the rho=1 central value, and the clock variance."""
import math, random
from fractions import Fraction
d = math.log2(4 / 3); g = math.log2(3); th = g / d
Phi = lambda v: 0.5 * (1 + math.erf(v / math.sqrt(2)))
print(f"d={d:.12f} theta={th:.9f} 2/d={2/d:.6f}")
for name, x in (("k=floor(4 sqrt j)", 2 * d ** 1.5), ("k=floor(sqrt j)", d ** 1.5 / 2)):
    print(f"{name}: x={x:.10f}  2Phi(x)-1={2*Phi(x)-1:.10f}")
# high precision of erf(sqrt2 d^1.5) by Taylor series in exact rationals of a 60-digit decimal x
def erf_series(xf, terms=60):
    x = Fraction(xf); s = Fraction(0); term = x; n = 0
    while n < terms:
        s += term / (2 * n + 1); n += 1; term = -term * x * x / n
    return s
arg = math.sqrt(2) * d ** 1.5
val = float(erf_series(arg)) * 2 / math.sqrt(math.pi)
print(f"erf(sqrt2 d^1.5) by rational Taylor series = {val:.12f}")
# L_{rho,z}(x) = rho * int_{u<v,u<=c} k_x(u,v) (1 - rho 1[v<=c+x]) du dv, p(v)=exp(-v^2)/sqrt(pi), c=z/sqrt2
p = lambda v: math.exp(-v * v) / math.sqrt(math.pi)
P = lambda v: 0.5 * (1 + math.erf(v))          # cdf of p
def L(rho, z, x, n=4000, lim=7.0):
    c = z / math.sqrt(2) if abs(z) < 1e8 else (lim if z > 0 else -lim)
    # integrate over u in [-lim, min(c,lim)]; inner v-integrals in closed form
    hi = min(c, lim); hstep = (hi + lim) / n; tot = 0.0
    for i in range(n):
        u = -lim + (i + 0.5) * hstep
        # int_{v>u} [p(u)p(v-x) - p(u-x)p(v)] dv and the same up to c+x
        full = p(u) * (1 - P(u - x)) - p(u - x) * (1 - P(u))
        if c + x > u:
            part = p(u) * (P(c) - P(u - x)) - p(u - x) * (P(c + x) - P(u))
        else:
            part = 0.0
        tot += (full - rho * part) * hstep
    return rho * tot
x4 = 2 * d ** 1.5; x1 = d ** 1.5 / 2
print(f"L(rho=1,z=0,x4)={L(1,0,x4):.6f}  closed 1/4-Phi(-sqrt2 x)^2={0.25-Phi(-math.sqrt(2)*x4)**2:.6f}")
for rho in (0.5, 0.9375):
    print(f"L(rho={rho},z=+inf,x4)={L(rho,1e9,x4):.6f}  closed={rho*(1-rho)*(2*Phi(x4)-1):.6f}")
print("lower-bound constant of (1): L(rho,z,x1) at x1=d^1.5/2, by split p=rho*Phi(z):")
for rho in (1.0, 0.9375, 0.5):
    print("  rho=%.4f: " % rho + "  ".join(f"z={z:+.1f}:{L(rho,z,x1):.5f}" for z in (-1.5, -0.5, 0, 0.5, 1.5, 1e9)))
# coalescing pair, simulated: two walks of variance 1/2 per unit time started at 0 and x, merge on meeting
rng = random.Random(5); n = 400; N = 60000; rho = 0.6; z = 0.3; c = z / math.sqrt(2)
for x in (x1, x4):
    cnt = 0; sep = 0
    for _ in range(N):
        a = 0.0; b = x; merged = False; s = math.sqrt(0.5 / n)
        for _ in range(n):
            a += rng.gauss(0, s)
            if merged: b = a
            else:
                b += rng.gauss(0, s)
                if b <= a: merged = True; b = a
        sep += not merged
        k1 = rng.random() < rho; k2 = k1 if merged else (rng.random() < rho)
        on1 = k1 and a <= c; on2 = k2 and b <= c + x
        cnt += (on1 and not on2)
    print(f"sim x={x:.4f}: separate {sep/N:.4f} vs 2Phi(x)-1={2*Phi(x)-1:.4f} (discrete-time bias up);"
          f" loss {cnt/N:.4f} vs L={L(rho,z,x):.4f}")
# clock variance: Var(tau) ~ 2 gamma^2 L / d^3 with L=log2 x, versus (2 theta)^2 * n/2 with n = L/d
print(f"variance per unit log2 x: random-walk heuristic {2*g*g/d**3:.6f}; paper (4): {(2*th)**2/2/d:.6f}")
