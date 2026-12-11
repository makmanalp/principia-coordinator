# Whole-ball first-link test into LowDonors classes, all s with s-2+b <= m+2, by CRT (exact).
import json,sys
from fractions import Fraction as F
exec(open('link2.py').read().split("SM=int")[0].replace("print(","pass;(lambda *a,**k:0)("))
tested=0; found=[]
for tau,m in balls:
    vv=9*tau+4
    for A,rho,b,r3 in cls:
        for s in range(2,m+4-b+1):
            den=3**(s-2); Mod3=den*3**b; M=1<<A
            for typ in ('c','9c-1'):
                E=5
                while True:
                    E+=1
                    n=E-10+s if typ=='c' else E-12+s
                    if n>=0 and 2**n>=3**s: break
                    bound=(2**E)*den if typ=='c' else ((2**E+1)*den)//9
                    p3=(den*r3-pow(2,n+10,Mod3)*vv)%Mod3; p2=(rho*den)%M
                    # CRT
                    P=(p3+Mod3*(((p2-p3)*pow(Mod3,-1,M))%M))%(Mod3*M) - Mod3*M
                    while -P<=bound:
                        tested+=1
                        x=F(P,den) if typ=='c' else 9*F(P,den)-1
                        if evens_to_m1(x,E): found.append(((tau,m),(A,rho,b,r3),typ,s,E,n,str(F(P,den))))
                        P-=Mod3*M
print('whole-ball first-link: CRT candidates within size bound',tested,'helpers found',len(found)); print(found[:10])
