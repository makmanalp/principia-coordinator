"""Finite cross-check of limit303: on the classes of nu mod 2^(V+1), V<=V1, count actual helpers at the label root
(treelib.helpers, complete backward list, no centre cap)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import lib303 as Lb, limit303 as Lm
def cls(a, nu, V):
    M2 = 1 << (V+1)
    r2 = nu.numerator * pow(nu.denominator, -1, M2) % M2
    r27 = Lb.r27_of(a)
    return (r2 + M2*((r27 - r2) * pow(M2, -1, 27) % 27)) % (27*M2)
def conf(a, which, V1):
    G = a+1 if which == 'U' else a-1
    nu = F(-1, 3**((G-1)//2))
    nhs = []; neq = True; oth = []; last = []
    for V in range(0, V1+1):
        r = cls(a, nu, V)
        L, U, B0, A = Lb.roots(a, r, V)
        neq &= (L != U)
        lab = U if which == 'U' else L
        hs = Lb.helpers(lab[0], lab[1], B0, A)
        nhs.append(len(hs)); last = hs
        oth.append(len(Lb.helpers(*(L if which == 'U' else U), B0, A)))
    return nu, nhs, neq, oth, last
if __name__ == "__main__":
    V1 = int(sys.argv[1])
    for a in range(int(sys.argv[2]), int(sys.argv[3])-1, -1):
        for which in 'UL':
            nu, nhs, neq, oth, last = conf(a, which, V1)
            full = Lm.enum(a, which)[5]
            print(f"a={a} {which} limit candidates={len(full)} | V<={V1}: nh at label: max={max(nhs)} last={nhs[-1]} sum={sum(nhs)}; L!=U always={neq}; other label nh last6={oth[-6:]}" + (f" last-depth helpers (alpha,s,b,arm)={[h[:4] for h in last][:6]}" if last else ""), flush=True)
