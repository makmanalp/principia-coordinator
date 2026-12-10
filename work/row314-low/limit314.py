"""Row 314, exact height a, original Three rank: wnest's -1-point test (n-04d92c0964, erichou's worker)
in the bottom-helper dyadic-split class (wlow/wsplit format), after Clot's row-224 carry-over.
Labels (ThreeSourceNormalForms.src314): L(n) = 1 + 2^a n, U(n) = 1 + 2^(a+4) n, source B = (U+1)/9,
46 + 162 z = 2^a n, n odd, so n = r81 mod 81.
Class: n = r + 81*2^t m.  Helper: h = alpha + 2^s 3^b m (b >= 2, alpha bottom, alpha = 1 mod 9)
       = c0 + M n,  M = 2^mu 3^eps, mu = s - t (any sign), eps = b - 4 >= EMIN = -2.
Price: M <= 2^(a+4)/9.
Point nu = -3^(-Gam), Gam = floor((G-1)/2), G = a+4 (U) or a (L): the label root is -1 on every class of nu.
An arm y (= h or 9h-1) meeting the label root: y(nu) reaches -1 with exactly
D = mu + eps + 2*arm - Gam halvings, so -2^D <= y(nu) <= -1.
usage: limit314.py aHi aLo [EMIN]"""
import sys, math
from fractions import Fraction as F

def halv_to_m1(y, D):
    h = 0
    while y != -1:
        if y > -1: return False
        if y.numerator & 1: y = (3*y+1)/2
        else:
            y = y/2; h += 1
            if h > D: return False
    return h == D

def mod2k(q, k): return q.numerator * pow(q.denominator, -1, 1 << k) % (1 << k)

def r81_of(a): return 46 * pow(pow(2, a, 81), -1, 81) % 81

def enum(a, which, emin=-2, rw=None):
    G = a+4 if which == 'U' else a
    Gam = (G-1)//2
    nu = F(-1, 3**Gam)
    r81 = r81_of(a) if rw is None else rw
    cap = F(2**(a+4), 9)
    tested = 0; raw = 0; full = []
    eps = emin
    while True:
        M3 = F(3)**eps
        mumax = math.floor(math.log2(cap / M3)) + 1
        while F(2)**mumax * M3 > cap: mumax -= 1
        mumin = Gam - 2 - eps
        if mumax < mumin:
            if eps >= 0: break
            eps += 1; continue
        for mu in range(mumin, mumax+1):
            M = F(2)**mu * M3
            w = 1 + M*(nu - r81)            # h(nu) = w mod 9 Z_3
            # h in Z[1/3], h - w in 9 Z_3
            den = w.denominator
            x = 0
            while den % 2 == 0: den //= 2; x += 1
            z3 = den                         # power of 3
            p = w.numerator                  # w = p / (2^x z3)
            j = (-p * pow(9*z3, -1, 1 << x)) % (1 << x) if x else 0
            h0 = w + F(9*j, 1 << x)
            assert h0.denominator % 2 == 1
            for arm in (0, 1):
                D = mu + eps + 2*arm - Gam
                if D < 0: continue
                lo = F(-2**D); hi = F(-1)
                if arm == 1: lo = (lo+1)/9; hi = (hi+1)/9
                k = math.ceil((lo - h0)/9)
                h = h0 + 9*k
                while h <= hi:
                    tested += 1
                    y = h if arm == 0 else 9*h - 1
                    if halv_to_m1(y, D):
                        raw += 1
                        row = (mod2k(h, 5) in (20, 18)) or (mod2k(h, 4) == 11)
                        c0 = h - M*nu
                        # price in the limit: M < cap, or M == cap and 9 c0 < 2
                        price = (M < cap) or (9*c0 < 2)
                        if row and price: full.append((mu, eps, arm, str(c0), str(h)))
                    h += 9
        eps += 1
    return nu, Gam, tested, raw, full

if __name__ == "__main__":
    emin = int(sys.argv[3]) if len(sys.argv) > 3 else -2
    for a in range(int(sys.argv[1]), int(sys.argv[2])-1, -1):
        for which in 'UL':
            nu, Gam, tested, raw, full = enum(a, which, emin)
            print(f"a={a} {which}=-1 nu={nu} Gam={Gam} tested={tested} reach(-1,D)={raw} candidates={len(full)} {full[:5]}", flush=True)
