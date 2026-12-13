"""Rational reconstruction: shortest vectors (p,q) with p = r*q mod 2^d (Lagrange-Gauss reduction).
Usage: python3 -I ratrec.py r d [r d ...]"""
import sys
def gauss(r, M):
    u, v = (M, 0), (r, 1)
    def n2(a): return a[0]*a[0] + a[1]*a[1]
    while True:
        if n2(u) < n2(v): u, v = v, u
        # reduce u by v
        m = (u[0]*v[0] + u[1]*v[1]); q = (2*m + n2(v)) // (2*n2(v))
        if q == 0: break
        u = (u[0]-q*v[0], u[1]-q*v[1])
    if n2(u) < n2(v): u, v = v, u
    return v, u
if __name__ == "__main__":
    a = sys.argv[1:]
    for i in range(0, len(a), 2):
        r, d = int(a[i]), int(a[i+1])
        s, l = gauss(r % (1 << d), 1 << d)
        print("r=%d mod 2^%d: shortest (p,q)=%s  next=%s   sqrt(M)=%d" % (r, d, s, l, int((1 << d) ** .5)))
