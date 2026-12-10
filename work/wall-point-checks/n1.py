"""N1: evaluate the ladder chain (row 314, height a, shell V, closed half) at a wall point n* of that class.
usage: n1.py a V [num den]   (default wall point: found by shellwalls-style search with j free bits)"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "row314-low")); sys.path.insert(0, os.path.join(here, "..", "past-the-walls"))
from fractions import Fraction as F
import lib314 as Lb
from ptw import cyc, T, weight, mod2k

def v2q(q):
    n = q.numerator; v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
def modq(q, M): return q.numerator * pow(q.denominator, -1, M) % M
def orbit_min_sign(x, steps=400):
    x = F(x); mx = x
    for _ in range(steps): x = T(x); mx = max(mx, x)
    return mx

def evaluate(a, V, nstar, cap=300, verbose=True):
    Gam = (a+3)//2; r81 = Lb.r81_of(a)
    s = 3**Gam*nstar + 1; Vs = v2q(s)
    U = 1 + 2**(a+4)*nstar; L = 1 + 2**a*nstar
    fU, fL = cyc(U), cyc(L)
    w = s / 2**Vs; w4 = modq(w, 4); half = "pV-half" if (w4 + pow(3, -Vs, 4)) % 4 == 0 else "closed-half"
    out = dict(a=a, V=Vs, fU=str(fU), fL=str(fL), half=half)
    if verbose: print(f"a={a} n*={nstar} shell V={Vs} w mod 4={w4} ({half}) fate U={fU} fate L={fL}")
    # the class of the ladder at depth d: n = rr + 162*2^(V+d) m
    for d in range(0, 8):
        Vc = Vs + d; mod2 = 1 << (Vc+1)
        x = modq(nstar, mod2)
        rr = next(x + mod2*t for t in range(81) if (x + mod2*t) % 81 == r81)
        ch, n = Lb.close(a, rr, Vc, cap)
        if ch is not None: break
    else:
        if verbose: print("  class of n* not closed to depth 7"); 
        out["closed"] = False; return out
    out["closed"] = True; out["depth"] = d; out["len"] = len(ch)
    mstar = (nstar - rr) / (162 * 2**Vc)
    assert mstar.denominator % 2 == 1
    Lr, Ur, B0, A = Lb.roots(a, rr, Vc)
    Bstar = (U + 1)/9
    if verbose: print(f"  class n = {rr} + 162*2^{Vc} m, closes at extra depth {d}, chain length {len(ch)}; m* = {mstar}; B(n*) = {Bstar} (>0: {Bstar>0})")
    nonpos = []; split = []
    for i, (al, aa, b) in enumerate(ch):
        h = al + 2**aa * 3**b * mstar
        f0, f1 = cyc(h), cyc(9*h - 1)
        price = F(weight(al % 64) * 2**aa * 3**b, 9 * 2**A)   # <= 1 means slope within the wallet (bottom weight)
        row = al % 288 if al % 2 == 0 else al % 144
        if h <= 0: nonpos.append(i)
        if f0 != f1: split.append(i)
        if verbose: print(f"  helper {i}: {al} + 2^{aa} 3^{b} m (row {row}, slope/cap {float(price):.4f}) h(n*) = {h} ~ {float(h):.6g}; fate h = {f0}, fate 9h-1 = {f1}{'  <= 0' if h <= 0 else ''}{'  SPLIT' if f0 != f1 else ''}")
    out["nonpos"] = nonpos; out["split"] = split
    # consistency of the chain at n*: fates along the chain L, arms..., U
    return out

if __name__ == "__main__":
    a, V = int(sys.argv[1]), int(sys.argv[2])
    nstar = F(int(sys.argv[3]), int(sys.argv[4]))
    print(evaluate(a, V, nstar))
