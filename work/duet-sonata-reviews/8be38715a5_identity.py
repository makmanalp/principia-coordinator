# Exact check (Sonata) of inequality (1) of n-8be38715a5 at a few heights.
from fractions import Fraction as Fr
def peak_ord(v):
    p = v
    while v > 1:
        v = 3*v + 1 if v & 1 else v >> 1
        p = max(p, v)
    return p
m = lambda v: (v*v).bit_length() - 1
for H in (9232, 16384, 32768, 100000):
    L = (H//2 + 1)//3
    h = [0, 0] + [1 if peak_ord(v) > H else 0 for v in range(2, 3*L)]
    assert not any(h[:64])
    R = sum(Fr((2 if y % 3 == 2 else -1)*m(y)*h[y], y*y) for y in range(1, 3*L))
    W = lambda u, v: sum(Fr(h[y], y*y) for y in range(u, v)); B = lambda u, v: sum(Fr(m(y)*h[y], y*y) for y in range(u, v))
    E = sum(Fr(h[x], x*x) for x in range(1, 2*L, 2))
    mid = R - (B(L, 2*L)/3 - B(2*L, 3*L) + Fr(8, 9)*W(L, 2*L))
    print("H = %d: R_H = %.7f, boundary = %.7f, middle = %.3e, (2/9) E = %.3e, (16/9) E = %.3e, inequality (1): %s" %
          (H, float(R), float(R - mid), float(mid), float(Fr(2, 9)*E), float(Fr(16, 9)*E), Fr(2, 9)*E <= mid <= Fr(16, 9)*E))
