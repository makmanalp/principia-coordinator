#!/usr/bin/env python3
"""Limit formula (20) of n-94f0448673 evaluated at the finite parameters of each row (rho=1):
z=(J-2n)/(theta sqrt(2n)), x=(d/2)k/sqrt(n), n=log2(S 2^j)/d; compare with our sampled loss shares."""
import math
d = math.log2(4/3); th = math.log2(3)/d; S = 2972033482752
p = lambda v: math.exp(-v*v)/math.sqrt(math.pi); P = lambda v: 0.5*(1+math.erf(v))
def L(rho, z, x, n=6000, lim=7.0):
    c = z/math.sqrt(2); hi = min(c, lim); h = (hi+lim)/n; tot = 0.0
    for i in range(n):
        u = -lim+(i+0.5)*h
        full = p(u)*(1-P(u-x)) - p(u-x)*(1-P(u))
        part = p(u)*(P(c)-P(u-x)) - p(u-x)*(P(c+x)-P(u)) if c+x > u else 0.0
        tot += (full-rho*part)*h
    return rho*tot
obs = {128: (0.2306, 0.0233), 512: (0.2233, 0.1810), 2048: (0.2145, 0.1911), 8192: (0.2074, 0.0428), 32768: (None, None)}
for j in (128, 512, 2048, 8192, 32768):
    n = (j+math.log2(S))/d; k = int(4*math.sqrt(j)); x = d/2*k/math.sqrt(n)
    z5 = (5*j-2*n)/(th*math.sqrt(2*n))
    print(f"j={j} n={n:.1f} x={x:.4f} z(5j)={z5:+.3f}: formula at J0 {L(1,0,x):.4f} (ours {obs[j][0]}), at 5j {L(1,z5,x):.5f} (ours {obs[j][1]}); on-time share at 5j: Phi(z)={0.5*(1+math.erf(z5/math.sqrt(2))):.4f}")
