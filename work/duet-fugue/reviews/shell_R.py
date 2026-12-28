"""R(h,t)=sum_{x in [2^h,2^{h+1})} (3/2)^{J_t(x)-t/2}, t=128h, for T(2n)=n,T(2n+1)=3n+2 and the mirror 3n+1 (own code)."""
from math import log
def R(h, mirror):
    t = 128*h; tot = 0.0; lg = log(1.5)
    for x0 in range(2**h, 2**(h+1)):
        x = x0; J = 0
        for _ in range(t):
            if x & 1: x = 3*(x >> 1) + (1 if mirror else 2); J += 1
            else: x >>= 1
        tot += 1.5**(J - t/2)
    return tot
for h in range(1, 12):
    a = R(h, False); b = R(h, True)
    print(h, 'T: R/2^h=%.3g  R^(1/h)=%.3g' % (a/2**h, a**(1/h)), '  mirror: R^(1/h)=%.4g' % (b**(1/h)), ' 1024')
print('mirror, split by terminal cycle (min element)')
for h in range(4, 12):
    t = 128*h; by = {}
    for x0 in range(2**h, 2**(h+1)):
        x = x0; J = 0
        for _ in range(t):
            if x & 1: x = 3*(x >> 1) + 1; J += 1
            else: x >>= 1
        # identify cycle minimum
        y = x; mn = x
        for _ in range(40):
            y = 3*(y >> 1) + 1 if y & 1 else y >> 1; mn = min(mn, y)
        by[mn] = by.get(mn, 0.0) + 1.5**(J - t/2)
    print(h, {k: '%.4g' % (v**(1/h)) for k, v in sorted(by.items())})
