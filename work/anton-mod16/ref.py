#!/usr/bin/env python3
"""Stdlib reference (Sorbet112): anton's mod-16 two-clock score (n-03f90ebe3e), exact rationals.
R_q(y) = (3y + q*2^{v2(y)})/4, half-integer -> cemetery. S_n = sqrt(pi n) * sum_{odd x<=Y_n} f(R_q^{n-2} x)/x,
f = +2 on 9,14 ; -1 on 2,5,10,13 ; 0 else. Y_n = (4/3)^n 2^{n^(2/3)}.
Also: H_n (list, tau(x)=n i.e. R-survival exactly n-1 steps), walk E, per-residue weights.
usage: ref.py q n_lo n_hi [--ymax N]   (Y_n floored; float floor is fine for these n)
"""
import sys, math
from fractions import Fraction
SC={9:2,14:2,2:-1,5:-1,10:-1,13:-1}
def Rq(y,q):
    v=(y&-y)
    z=3*y+q*v
    if z%4: return None
    return z//4
def Y(n): return math.floor((4/3)**n*2**(n**(2/3)))
def X(n): return (4/3)**n
def walk(x,q,n):
    """shortcut walk e_t (+1 odd,-1 even): return (hit_time or None among t<=2n, e_{2n-2} if survived, step parity at 2n-2)"""
    e=0; res=None
    for t in range(0,2*n):
        if t==2*n-2 and e==0: res=(x&1)   # distance 2 at 2n-2, next step parity
        if x&1: x=(3*x+q)//2; e+=1
        else: x//=2; e-=1
        if e==2: return t+1,None
    return None,res
def run(q,n):
    y_max=Y(n); S=Fraction(0); H=Fraction(0); Ew=Fraction(0); Ow=Fraction(0)
    cls={r:Fraction(0) for r in range(16)}; first_pos=None; pref=Fraction(0)
    for x in range(1,y_max+1,2):
        y=x; ok=True
        for _ in range(n-2):
            y=Rq(y,q)
            if y is None: ok=False;break
        if ok:
            cls[y%16]+=Fraction(1,x); S+=SC.get(y%16,0)*Fraction(1,x)
            # L(x)=n-1 ?
            z=Rq(y,q)
            if z is not None and Rq(z,q) is None: H+=Fraction(1,x)
        ht,res=walk(x,q,n)
        if ht==2*n: pass
        if res==0: Ew+=Fraction(1,x)
        if res==1: Ow+=Fraction(1,x)
        if ok: pref+=SC.get(y%16,0)*Fraction(1,x)
        if q==1 and n==11 and ok and first_pos is None and pref>0: first_pos=(x,pref)
    return S,H,Ew,Ow,cls,first_pos
if __name__=="__main__":
    q=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3])
    for n in range(lo,hi+1):
        S,H,Ew,Ow,cls,fp=run(q,n); c=math.sqrt(math.pi*n)
        neg=sum(cls[r] for r in (2,5,10,13)); pos=cls[9]+cls[14]
        print(f"q={q} n={n} Yn={Y(n)} S_n={c*float(S):.6f} H={c*float(H):.6f} W(9,14)={c*float(pos):.6f} Wneg={c*float(neg):.6f} Ewalk={c*float(Ew):.6f} Owalk={c*float(Ow):.6f} 2H-E={c*float(2*H-Ew):.6f} firstpos={fp and (fp[0],float(fp[1]))}")
