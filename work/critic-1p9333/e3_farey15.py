# Section 15 of anton's "Angular energy across Collatz scales": own check of the inverse-residue spacing
#   #{u primitive, L0 <= |u| < 2 L0 : mu(u) mod 1 in I} << 1 + L0^2 |I|,  mu(u) = u.z/|u|^2, det(u,z) = 1,
# and of the Farey approximation |mu - z_j/u_j| <= sqrt(2)/|u|^2 mod 1 (j = larger coordinate).
# Also the "height twice" count: for fixed (u1,u2,u3), #{(u4,b)} with |b + sum mu_i| <= D/J^4.
import math, bisect, random, sys
from math import gcd
from fractions import Fraction as Fr
def egcd(a, b):
    if b == 0: return (abs(a), (1 if a >= 0 else -1), 0)
    g, s, t = egcd(b, a % b)
    return (g, t, s - (a//b)*t)
def annulus(L0):
    out = []
    for x in range(-2*L0, 2*L0+1):
        for y in range(-2*L0, 2*L0+1):
            n2 = x*x + y*y
            if not (L0*L0 <= n2 < 4*L0*L0) or gcd(abs(x), abs(y)) != 1: continue
            g, s, t = egcd(x, y)              # s x + t y = 1
            z = (-t, s)                       # det(u,z) = x*s + y*t = 1
            assert x*z[1] - y*z[0] == 1
            num = (x*z[0] + y*z[1]) % n2
            mu = Fr(num, n2)
            j = 0 if abs(x) >= abs(y) else 1
            uj = (x, y)[j]; zj = z[j]
            diff = (mu - Fr(zj, uj)) % 1
            diff = min(diff, 1 - diff)
            assert diff*diff*n2*n2 <= 2, (x, y)
            out.append(num / n2)
    return sorted(out)
for L0 in (25, 50, 100, 148, 200):
    mus = annulus(L0); n = len(mus); ext = mus + [m + 1.0 for m in mus]
    res = []
    for c in (0.25, 1.0, 4.0, 16.0, 64.0):
        w = c/(L0*L0); mx = 0
        for i in range(n):
            j = bisect.bisect_right(ext, mus[i] + w)
            if j - i > mx: mx = j - i
        res.append("%g:%d(%.2f)" % (c, mx, mx/(1+c)))
    print("L0=%3d primitive u: %6d ; max count in an arc of length c/L0^2, as c:max(max/(1+c)) = %s" % (L0, n, "  ".join(res)))
# "height twice": J = L0, fixed random (u1,u2,u3); count (u4, integer b) with |b + mu1+mu2+mu3+mu4| <= D/J^4
random.seed(12345)
for L0 in (50, 100):
    mus = annulus(L0); n = len(mus); ext = [m - 1.0 for m in mus] + mus + [m + 1.0 for m in mus]
    for Dexp in (2.0, 2.5, 3.0, 4.0, 4.5):
        D = L0**Dexp; w = D/L0**4; worst = 0
        for trial in range(2000):
            s = (mus[random.randrange(n)] + mus[random.randrange(n)] + mus[random.randrange(n)]) % 1.0
            # need mu4 in [-s - w, -s + w] mod 1, counted with integer shifts b
            if w >= 0.5:
                cnt = 0
                lo, hi = -s - w, -s + w
                k0 = math.floor(lo) - 1
                for k in range(k0, math.ceil(hi) + 2):
                    a = bisect.bisect_left(mus, lo - k); b = bisect.bisect_right(mus, hi - k); cnt += max(0, b - a)
            else:
                c0 = (-s) % 1.0
                a = bisect.bisect_left(ext, c0 - w); b = bisect.bisect_right(ext, c0 + w); cnt = b - a
            worst = max(worst, cnt)
        print("  J=%d D=J^%.1f: max over 2000 random (u1,u2,u3) of #(u4,b) = %d ; 1+D/J^2 = %.1f ; ratio %.2f" % (L0, Dexp, worst, 1 + D/L0**2, worst/(1 + D/L0**2)))
