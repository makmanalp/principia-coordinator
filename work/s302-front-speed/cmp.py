"""alpha* (odd-step front, note n-a00c72b137) vs Lagarias-Weiss 1992 beta_BP (first birth, eq 3.13-3.16).
Normalisation: alpha = n/j (shortcut steps per odd step). L-W generation k = shortcut steps; location = ln(size ratio).
Stdlib only."""
import math
L2, L3 = math.log(2), math.log(3)
def H(q): return -q*math.log(q)-(1-q)*math.log(1-q)
def bis(f, lo, hi):
    for _ in range(200):
        m = (lo+hi)/2
        if f(m) < 0: lo = m
        else: hi = m
    return lo
alpha = bis(lambda a: a*H(1/a)-L3, math.log2(3), 3)
# L-W: mu(a)=inf_{t>=0} e^{at} E[sum e^{-t loc}]; per generation mean offspring: 1 child at +ln2, 1/3 child at ln2-ln3.
# phi(t)=2^{-t}(1+(1/3)*3^{t}) ; beta = inf{a: inf_t e^{a t} phi(t) >=1}
def delta(a):  # log mu(a)
    return min(a*t+math.log(2**-t*(1+3**(t-1))) for t in [i*1e-3 for i in range(0,60000)])
beta = bis(delta, 0.0, 0.1)
print("alpha* =", alpha)
print("beta_BP (Lagarias-Weiss eq 3.14, recomputed) =", beta)
print("ln2*(1-log2(3)/alpha*) =", L2*(1-math.log2(3)/alpha))
print("gamma_BP = 1/beta =", 1/beta)
print("8/5 threshold: ln2*(1-log2(3)/1.6) =", L2*(1-math.log2(3)/1.6))
