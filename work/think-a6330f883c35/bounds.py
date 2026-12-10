# think-a6330f883c35: union bounds.   python3 -I bounds.py tree54.txt
# F(C) = sum over all D/I words U (a letters, b letters I) with 2^a/3^b <= C of 3^-b
#      = sum_a sum_{b >= bmin(a)} C(a,b) 3^-b ;  tail a > a0 is <= C^s lam(s)^a0/(1-lam(s)), lam(s)=2^-s(1+3^(s-1)).
import sys
from math import lgamma, log, sqrt, exp, ceil
from fractions import Fraction as Fr
K = 196609
def lam(s): return 2**-s*(1+3**(s-1))
def F(C, a0=3000):
    lc = log(C); tot = 0.0; l2 = log(2); l3 = log(3)
    for a in range(a0+1):
        b = max(int(ceil((a*l2 - lc)/l3 - 1e-9)), 0)   # 1e-9 slack: may include one extra term (upper bound)
        if b > a: continue
        t = exp(lgamma(a+1) - lgamma(b+1) - lgamma(a-b+1) - b*l3); s = 0.0
        while b <= a and t > 1e-300:
            s += t; t *= (a-b)/(3.0*(b+1)); b += 1
            if t < s*1e-18: break
        tot += s
    s = 1.488
    return tot*(1+1e-9) + C**s*lam(s)**a0/(1-lam(s))
def F_exact(C, a0):            # C Fraction; exact partial sum (slow), for cross-checking F
    from math import comb
    tot = Fr(0)
    for a in range(a0+1):
        b = 0; lhs = (1 << a)*C.denominator; p = C.numerator
        while lhs > p: p *= 3; b += 1
        if b <= a: tot += Fr(sum(comb(a, bb)*3**(a-bb) for bb in range(b, a+1)), 3**a)
    return float(tot)
if __name__ == "__main__":
    c = Fr(9*K, 2)*Fr(3, 2)**16
    print("cross-check a<=400: exact %.12g float %.12g" % (F_exact(c, 400), F(float(c), 400) - float(c)**1.488*lam(1.488)**400/(1-lam(1.488))))
    print("== A: predecessor covers (constant 4.5K). bound = 3^-(E+5) F(4.5K 1.5^E) + 1.5/243")
    for E in range(2, 27):
        C = 4.5*K*1.5**E; f = F(C); bA = f/3**(E+5) + 1.5/243
        print("E=%d A=%d F/C=%.4f boundA=%.6g %s" % (E, E-2, f/C, bA, "< 2/3" if bA < 2/3 else ""))
    cnt = {}
    for line in open(sys.argv[1]):
        h, c = line.split(); cnt[int(h)] = int(c)
    H = max(cnt)
    print("== B: merge covers at (-1,beta). tree H=%d, sum cnt(h)/2^h = %.4f, cnt(H)/cnt(H-1)=%.4f" % (H, sum(c/2**h for h, c in cnt.items()), cnt[H]/cnt[H-1]))
    G3 = sum((2/3)**g*sqrt(g+1) for g in range(1, 400))
    s2 = 1.8; cs = 1/(1-lam(s2))
    for E in range(15, 31):
        X = 6.75*K*1.5**E
        assert 6.75*K*(2/3)**E*sqrt(E+1) < 2**E + 1        # no fully deterministic word
        T0 = 1.5/243
        T1 = F(X)/3**(E+5)
        T2 = sum(c*F(X/2**h, 1500) for h, c in cnt.items())/3**(E+5)
        T2t = cs*X**s2*2**(-(s2-1)*H)/(2*(2**(s2-1)-1))/3**(E+5)   # h>H: cnt(h) <= 2^(h-1), F(C) <= cs*C^s2
        T3 = 6.75*K/243/2**E*G3
        tot = T0+T1+T2+T2t+T3
        print("E=%d A=%d T1=%.4g T2=%.4g T2tail=%.4g T3=%.4g total=%.5f %s" % (E, E-2, T1, T2, T2t, T3, tot, "< 2/3" if tot < 2/3 else "")); sys.stdout.flush()
