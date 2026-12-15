#!/usr/bin/env python3
# Task 4: independent recomputation (stdlib ints, no gmpy2) of pieces of n-39b0d00267's arithmetic.
#  (a) log2(3) convergents at 2000 bits vs known list; (b) p=65536 example: 17600th convergent of p*rho (integer part first), g bits, gcd(K,N), 0<N ln2-K ln3<1/g
#  (c) page-7 certificate premise: for 32<=p<80, 1<=g<=2*ceil(.297p): no integer N with 0 < N-g*p*rho < 6*2^(-.315p)/(g*ln2)   [from 0<N/g-p*rho<6*2^(-.315p)/(g^2 ln2)]
#  (d) count of 'relevant convergents' of p*rho with denominator <= 2*ceil(.297p), summed over p=32..79
import sys, math
from fractions import Fraction
def atanh_inv(m,b):   # floor(2^b * atanh(1/m)), error < number of terms
    s=0; t=(1<<b)//m; m2=m*m; j=0
    while t:
        s+=t//(2*j+1); t//=m2; j+=1
    return s
def logs(b):
    ln2=2*atanh_inv(3,b); ln3=2*atanh_inv(2,b)  # ln3=2*atanh(1/2)
    return ln2,ln3
def cf(num,den,n):
    out=[]
    while den and len(out)<n:
        a=num//den; out.append(a); num,den=den,num-a*den
    return out
def convs(a):
    p0,p1,q0,q1=1,a[0],0,1; yield (p1,q1)
    for x in a[1:]:
        p0,p1=p1,x*p1+p0; q0,q1=q1,x*q1+q0; yield (p1,q1)
if __name__=="__main__":
    # (a)
    b=4000; ln2,ln3=logs(b); a=cf(ln3,ln2,30); print("log2 3 CF:",a[:25])
    print("first convergents:",[ (P,Q) for P,Q in list(convs(a))[:12]])
    # (b)
    b=140000; ln2,ln3=logs(b)
    p=65536; A=cf(p*ln3,ln2,17700)
    cv=list(convs(A)); N,g=cv[17599]   # 17,600th counting the integer part first
    for idx in (17598,17599,17600):
        N,g=cv[idx]; K=g*p
        lam=N*ln2-K*ln3     # scaled by 2^b
        print(f"conv #{idx+1}: g bits={g.bit_length()} N bits={N.bit_length()} gcd(K,N)={math.gcd(K,N)} 0<Λ? {lam>0}  Λ*g<1 ? {lam*g < (1<<b)}  (g in (2^30000,2^31000): {2**30000<g<2**31000})")
    # (c)
    b=400; ln2,ln3=logs(b); rho=Fraction(ln3,ln2)  # ratio of scaled ints, accurate ~ 2^-390
    worst=None; npairs=0
    for p in range(32,80):
        for g in range(1,2*math.ceil(0.297*p)+1):
            x=g*p*rho; N=math.floor(x)+1; delta=Fraction(N)-x   # smallest positive N-gp*rho
            bound=6*2**(-0.315*p)/(g*math.log(2))
            ratio=float(delta)/bound; npairs+=1
            if worst is None or ratio<worst[0]: worst=(ratio,p,g)
    print("(c) pairs checked",npairs,"min delta/bound =",worst, "(>1 means excluded)")
    # (d)
    tot=0; per={}
    for p in range(32,80):
        qs=[Q for P,Q in convs(cf(p*ln3,ln2,60))]; lim=2*math.ceil(0.297*p)
        per[p]=sum(1 for Q in qs if Q<=lim); tot+=per[p]
    print("(d) convergents of p*rho with denominator <=2*ceil(.297p), p=32..79: total",tot, "range per p",min(per.values()),max(per.values()))
    print("   lengths 32..79:",len(per),"; 498/48=%.1f intervals per length, 151/48=%.1f, 521/48=%.1f"%(498/48,151/48,521/48))
