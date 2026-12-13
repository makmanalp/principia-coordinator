"""Classify height-one world callers c = 82 + 576u (u rational, odd denominator) in the ray-40 partition of n-93046c6e88:
ray 40: u = U mod N (U = 46916267171, N = 2^24 3^7); (2,k): u = rho + 2^(k-1) mod 2^k; (3,m,e): u = rho + e 2^24 3^(m-1) mod 2^24 3^m;
point: u = rho (as a rational: the R = -1 point). Residues are 2-adic/3-adic."""
from fractions import Fraction as F
U, N, RHO = 46916267171, 2**24 * 3**7, 10224495779
def res(x, m):
    x = F(x); return x.numerator * pow(x.denominator, -1, m) % m
def piece(c):
    c = F(c); u = (c - 82) / 576
    if res(u, N) == U % N:
        R = (u - U) / N
        return "ray40 R=%s" % R
    for k in range(1, 25):
        if res(u, 2**k) == (RHO + 2**(k-1)) % 2**k and res(u, 2**(k-1)) == RHO % 2**(k-1):
            return "(2,%d)" % k
    for m in range(1, 8):
        M = 2**24 * 3**m
        for e in (1, 2):
            if res(u, M) == (RHO + e * 2**24 * 3**(m-1)) % M and res(u, M // 3) == RHO % (M // 3):
                return "(3,%d,%d)" % (m, e)
    return "point?" if u == RHO else "u=rho mod N but not the point: u=%s" % u
def on_k18(c):  # k = 18 Shield sub-ray B = 12795861003431698 + 2^29 3^16 t
    t = (F(c) - 12795861003431698) / (2**29 * 3**16)
    return (t.denominator % 2 == 1 and t.denominator % 3 != 0), t
if __name__ == "__main__":
    import sys
    for s in sys.argv[1:]:
        c = F(s); print(s, piece(c), "k18 sub-ray t =", on_k18(c)[1] if on_k18(c)[0] else None)
