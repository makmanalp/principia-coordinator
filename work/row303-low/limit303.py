"""Row 303, exact height a, original Three rank: wnest's -1-point test (n-04d92c0964, erichou's worker) in the
bottom-helper dyadic-split class (wlow/wsplit format), after Clot (row 224) and Pillock (row 314).
Labels (ThreeSourceNormalForms.src303): L(n) = 1 + 2^(a-1) n, U(n) = 1 + 2^(a+1) n, B = (1 + 2^a n)/3, n = r27 mod 27.
Class: n = r + 27*2^t m.  Helper: h = alpha + 2^s 3^b m (b >= 2, alpha in a bottom row, so h = 1 mod 9)
       = c0 + M n,  M = 2^mu 3^eps, mu = s - t (any sign), eps = b - 3 >= EMIN = -1.
Price: M <= 2^a/3 (and 3 c0 < 1 if equal).
Point nu = -3^(-floor((G-1)/2)), G = a+1 (U) or a-1 (L): the label 1 + 2^G n is -1-bound at nu.
Gamma = G - (halvings of the label's orbit at nu before -1), COMPUTED by iteration (not by formula).
An arm y (= h or 9h-1) meeting the label on a class of nu: y(nu) reaches -1 with exactly
D = mu + eps + 2*arm - Gamma halvings, so -2^D <= y(nu) <= -1.
usage: limit303.py aHi aLo [EMIN]"""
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

def grade_at(G, nu):
    """grade (k+E on arrival) of 1 + 2^G n at nu if its orbit reaches -1, else None"""
    y = 1 + F(2**G)*nu; h = 0; seen = set()
    while y != -1:
        if y > -1 or y in seen: return None
        seen.add(y)
        if y.numerator & 1: y = (3*y+1)/2
        else: y = y/2; h += 1
    return G - h

def mod2k(q, k): return q.numerator * pow(q.denominator, -1, 1 << k) % (1 << k)
def r27_of(a): return 2 * pow(pow(2, a, 27), -1, 27) % 27

PRICEONLY = []
def enum(a, which, emin=-1, rw=None):
    G = a+1 if which == 'U' else a-1
    Go = a-1 if which == 'U' else a+1
    nu = F(-1, 3**((G-1)//2))
    Gam = grade_at(G, nu); assert Gam is not None
    other = grade_at(Go, nu)
    r27 = r27_of(a) if rw is None else rw
    cap = F(2**a, 3)
    tested = 0; raw = 0; full = []; global PRICEONLY; PRICEONLY = []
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
            w = 1 + M*(nu - r27)            # h(nu) = w mod 9 Z_3
            den = w.denominator
            x = 0
            while den % 2 == 0: den //= 2; x += 1
            z3 = den
            p = w.numerator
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
                        price = (M < cap) or (3*c0 < 1)
                        if price: PRICEONLY.append((mu, eps, arm, str(c0), str(h), mod2k(h, 6)))
                        if row and price: full.append((mu, eps, arm, str(c0), str(h)))
                    h += 9
        eps += 1
    return nu, Gam, other, tested, raw, full

if __name__ == "__main__":
    emin = int(sys.argv[3]) if len(sys.argv) > 3 else -1
    for a in range(int(sys.argv[1]), int(sys.argv[2])-1, -1):
        for which in 'UL':
            nu, Gam, other, tested, raw, full = enum(a, which, emin)
            print(f"a={a} {which}=-1 nu={nu} Gam={Gam} other_grade={other} tested={tested} reach(-1,D)={raw} candidates={len(full)} {full[:4]}", flush=True)
