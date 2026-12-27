"""Coda: independent replay of n-629b4c9857 §4 table (stdlib, exact integers).
For M=65536, region [6M,8M): y passes test (4) for clock j if forward z_{t+1}=(3z_t+F(z_t))/2^{b_t}, F=2^{v2(z)} in {1,2,4},
stays integral through t=0..H-1 (and F(z_H)<=4), and a backward chain z_t=(2^{b_t}z_{t+1}-f)/3 with F(z_t)=f exists down to t=-H."""
import sys

def flo(k):  # floor(k*log2 3) exactly, via bit lengths of 3^|k|
    if k >= 0: return (3 ** k).bit_length() - 1
    return -((3 ** (-k)).bit_length())  # 3^n is never a power of two, so this is the exact floor

def word(j, H):
    return {t: flo(t + 1 - j) - flo(t - j) for t in range(-H, H)}

def v2f(z):
    return z & -z

def passes(y, b, H):
    z = y
    for t in range(0, H):
        f = v2f(z)
        if f > 4: return False
        num = 3 * z + f
        if num % (1 << b[t]): return False
        z = num >> b[t]
    if v2f(z) > 4: return False
    if v2f(y) > 4: return False
    def back(z1, t):  # find z_t from z_{t+1}=z1, t decreasing
        if t < -H: return True
        for f in (1, 2, 4):
            num = (z1 << b[t]) - f
            if num > 0 and num % 3 == 0:
                z = num // 3
                if v2f(z) == f and back(z, t - 1): return True
        return False
    return back(y, -1)

M = 65536; lo, hi = 6 * M, 8 * M
for H in [int(a) for a in sys.argv[1:]] or [8, 10, 12]:
    words = [word(j, H) for j in range(-H, H + 1)]
    centers = sorted({y for y in range(lo, hi) for b in words if passes(y, b, H)})
    pts = [lo] + centers + [hi]
    gaps = [(pts[i + 1] - pts[i], pts[i], pts[i + 1]) for i in range(len(pts) - 1)]
    g = max(gaps)
    print(f"H={H}: clocks={len(words)} distinct centers={len(centers)} largest empty open interval={g[0]} at ({g[1]},{g[2]})", flush=True)
