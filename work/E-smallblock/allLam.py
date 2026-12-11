#!/usr/bin/env python3
"""All-length bound (Gormless13).  For every factor (pattern) of length L of the threshold word and every ray i:
   A_i = sum_{k=i..Ktop} beta^(k-i) Clo(L, Ktop-k),  B_i = sum beta^(k-i) Dhi(L, Ktop-k),  report min A_i/B_i.
k = height of the prefix (length Lam-L) above the ballot boundary; Ktop = O - mo[Lam-L]; Clo/Dhi from quasi.back.
Valid for all Lam with N_{Lam-L}(o+1) >= beta N_{Lam-L}(o) for o < O (Lemma 4 of n-21d0f846ce): beta=1/2, Lam(2-3 log_3 2) >= 2L-2.
The threshold word s_j = mo[j+1]-mo[j] is Sturmian (slope log_3 2), so it has exactly L+1 factors of length L: we assert that
the scan found L+1 distinct patterns, hence all.   usage: allLam.py L [SCAN]"""
import sys,os
from fractions import Fraction
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import quasi as Q
L=int(sys.argv[1]); SCAN=int(sys.argv[2]) if len(sys.argv)>2 else 60000
for r in range(45,L+1):   # crude but valid full-cylinder bounds for large r
    fl=(1<<(r-1))//9; q=fl//6561
    Q.GMIN[r]=q*4825; Q.GMAX[r]=((fl+1)//6561+1)*4825; Q.FL[r]=fl; Q.FULL[r]=(fl,fl+1,Q.GMIN[r],Q.GMAX[r])
mo=[0]*(SCAN+2); o=0; p3=1; p2=1
for j in range(SCAN+2):
    while p3<p2: o+=1; p3*=3
    mo[j]=o; p2*=2
pats={}
for Lam in range(L+8,SCAN+1):
    O=mo[Lam]; pat=tuple(O-mo[Lam-r] for r in range(L+1)); pats.setdefault(pat,Lam)
print("L",L,"distinct patterns",len(pats),"(Sturmian count L+1 =",L+1,")"); assert len(pats)==L+1
beta=Fraction(1,2); worst=(2,None); T1=Fraction(135005,10**6); T2=Fraction(13125,10**5)
worstfull=1
for pat,Lam in pats.items():
    tab=Q.back(pat,L); K=pat[L]; F=Q.FULL[L]
    def val(k):
        h=K-k
        return (F[2],F[1]) if h<=0 else (tab[h][2],tab[h][1])
    A=B=0
    for i in range(K,-1,-1):      # A_i = c_i + beta*A_{i+1}
        c,d=val(i); A=c+beta*A; B=d+beta*B
        if B>0 and A/B<worst[0]: worst=(A/B,(Lam,i,K))
print("beta=1/2: min over patterns and rays of A_i/B_i = %.6f"%worst[0],"at (first Lam, ray, Ktop)",worst[1])
print("  > 27001/200000:",worst[0]>Fraction(27001,200000)," >= 0.13125:",worst[0]>=T2, " valid for Lam >=",-(-(2*L-2)*100000//10721))
