"""Secondary -1 points inside the shells: p_V with 3^Gam p + 1 = 2^V w, w = -3^(-V)  (U escalates to -2, then -1).
Same enumeration as ptw.enum but at an arbitrary rational point. usage: ptw2.py a Vlo Vhi [k]"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from ptw import r81_of, weight, mod2k, halv_to_m1, T, cyc

def grade_at(a, p):
    y = 1 + 2**(a+4)*p; h = 0; s = 0
    while y != -1:
        if y > -1: return None
        if y.numerator & 1: y = (3*y+1)/2
        else: y = y/2; h += 1
        s += 1
    return a + 4 - h

def enum_at(a, p, emin, rw):
    gr = grade_at(a, p); cap = F(2**(a+4), 9); res = []; tested = 0; eps = emin
    while True:
        M3 = F(3)**eps
        mumax = math.floor(math.log2(cap / M3)) + 1
        while F(2)**mumax * M3 > cap: mumax -= 1
        mumin = gr - 2 - eps
        if mumax < mumin:
            if eps >= 0: break
            eps += 1; continue
        for mu in range(mumin, mumax+1):
            M = F(2)**mu * M3
            w = 1 + M*(p - rw)
            den = w.denominator; x = 0
            while den % 2 == 0: den //= 2; x += 1
            j = (-w.numerator * pow(9*den, -1, 1 << x)) % (1 << x) if x else 0
            h0 = w + F(9*j, 1 << x)
            for arm in (0, 1):
                D = mu + eps + 2*arm - gr
                if D < 0: continue
                lo = F(-2**D); hi = F(-1)
                if arm == 1: lo = (lo+1)/9; hi = (hi+1)/9
                h = h0 + 9*math.ceil((lo - h0)/9)
                while h <= hi:
                    tested += 1
                    if halv_to_m1(h if arm == 0 else 9*h-1, D):
                        wt = weight(mod2k(h, 6))
                        if wt*M < cap or (wt*M == cap and 9*(h - M*p) < 2): res.append((float(wt*M/cap), wt, mu, eps, arm, str(h), str(h - M*p)))
                    h += 9
        eps += 1
    return gr, tested, res

if __name__ == "__main__":
    a = int(sys.argv[1]); Gam = (a+3)//2; k = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    for V in range(int(sys.argv[2]), int(sys.argv[3])+1):
        for name, w in (("w=-3^-V (U: ..,-2,-1)", F(-1, 3**V)), ("w=-5/3^V (U: ..,-6,-3,-4,-2,-1)", F(-5, 3**V)), ("w=-3^-(V+1) (U: ..,-4/3,-2/3: leaves)", F(-1, 3**(V+1)))):
            p = (2**V*w - 1)/3**Gam
            if grade_at(a, p) is None:
                print(f"a={a} V={V} {name}: U(p) not in the -1 basin; cycle {cyc(1 + 2**(a+4)*p)}"); continue
            tot = 0; allr = []
            for t in range(3**k):
                gr, tested, res = enum_at(a, p, -2-k, r81_of(a) + 81*t); tot += tested; allr += res
            L = 1 + 2**a*p
            print(f"a={a} V={V} {name}: grade={gr} L(p)->cycle {cyc(L)} tested={tot} paid helpers on the U root={len(allr)} {sorted(allr)[:3]}", flush=True)
