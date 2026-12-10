"""Limit enumeration (after wnest n-04d92c0964) for row 224 at exact height J, bottom-helper class of
n-5117fe9187 / n-2dd4816449.  Point nu: the cofactor value where one label (U or L) equals -1.
A helper on the class n = r + 18*2^V m is alpha + 2^a 3^b m = c0 + M n, M = 2^mu 3^eps, mu = a-V-1 (any sign),
eps = b-2 >= 0, c0 = alpha - M r in 2^min(mu,0) Z.  Price: M <= 2^(J+2).
If an arm meets the label at -1: arm value y at nu reaches -1 with exactly D halvings,
D = (mu+eps [+2 for upper arm]) - Gamma, and -2^D <= y <= -1."""
import sys, math
from fractions import Fraction as F
def Tq(z):
    return (3*z+1)/2 if z.numerator & 1 else z/2
def run(x,a):
    o=0
    for _ in range(a):
        if x&1: x=(3*x+1)>>1;o+=1
        else: x>>=1
    return x,o
def halv_to_m1(y, D):
    """True iff orbit of y reaches -1 with exactly D halvings"""
    h=0; seen=set()
    while y!=-1:
        if y in seen or y>-1: return False
        seen.add(y)
        if y.numerator&1: y=(3*y+1)/2
        else:
            y=y/2; h+=1
            if h>D: return False
    return h==D
def mod2k(q,k):  # rational with odd denominator mod 2^k
    return q.numerator*pow(q.denominator,-1,1<<k)%(1<<k)
def mod9(q):     # rational with denominator prime to 3
    return q.numerator*pow(q.denominator,-1,9)%9
def enum(J, which, verbose=False):
    cL,oL=run(20,J+2); cU,oU=run(179,J+2); oU+=2
    if which=='U': nu=F(-1-cU,3**oU); Gam=oU; other=cL+3**oL*nu
    else: nu=F(-1-cL,3**oL); Gam=oL; other=cU+3**oU*nu
    r9=[r for r in range(9) if (pow(2,J,9)*r)%9==2][0]
    raw=0; full=[]; tested=0
    mu=J+2
    while True:
        emax=int(math.floor((J+2-mu)*math.log(2)/math.log(3)+1e-12))
        while 3**(emax+1)*F(2)**mu<=2**(J+2): emax+=1
        while emax>=0 and 3**emax*F(2)**mu>2**(J+2): emax-=1
        if mu+emax+2-Gam<0 and mu<0: break
        for eps in range(0,emax+1):
            M=F(2)**mu*3**eps
            for arm in (0,1):
                D=mu+eps+2*arm-Gam
                if D<0: continue
                # helper value h = c0 + M nu, c0 in step*Z, h 2-adic integer
                step=F(2)**min(mu,0)
                base=M*nu
                # find c0 in step*Z with h=c0+base having odd denominator; then h ranges over h0+Z
                h0=None
                for j in range(int(1/step)):
                    h=base+j*step
                    if h.denominator&1: h0=h; break
                if h0 is None: continue
                # y = h (arm 0) or 9h-1 (arm 1), -2^D <= y <= -1
                lo=F(-2**D); hi=F(-1)
                if arm==0: hmin,hmax=lo,hi
                else: hmin,hmax=(lo+1)/9,(hi+1)/9
                k=math.ceil(hmin-h0)
                h=h0+k
                while h<=hmax:
                    tested+=1
                    y=h if arm==0 else 9*h-1
                    if halv_to_m1(y,D):
                        raw+=1
                        c0=h-base
                        ok9=mod9(c0+M*r9)==1 if (c0+M*r9).denominator%3 else False
                        row=(mod2k(h,5) in (20,18)) or (mod2k(h,4)==11)
                        if ok9 and row: full.append((mu,eps,arm,str(c0),str(h)))
                    h+=1
        mu-=1
    return nu,other,Gam,tested,raw,full
if __name__=="__main__":
    for J in range(int(sys.argv[1]),int(sys.argv[2])-1,-1):
        for which in 'UL':
            nu,other,Gam,tested,raw,full=enum(J,which)
            print(f"J={J} {which}=-1 nu={nu} other={other} Gamma={Gam} tested={tested} reach(-1,D)={raw} bottom&1mod9={len(full)} {full[:4]}",flush=True)
