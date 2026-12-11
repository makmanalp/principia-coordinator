#!/usr/bin/env python3
"""Final table: exact quasi-block bounds per bit length.  usage: table.py LMAX [RMAX]   (writes table.out lines: Lam num den dlo W)"""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import quasi as Q
from fractions import Fraction
LMAX=int(sys.argv[1]); RMAX=int(sys.argv[2]) if len(sys.argv)>2 else 40
mo=[0]*(LMAX+2); o=0; p3=1; p2=1
for j in range(LMAX+2):
    while p3<p2: o+=1; p3*=3
    mo[j]=o; p2*=2
cur={5:1}; cache={}; res={}; W={}; lem4=0
for j in range(7,LMAX+1):
    nx={}; need=mo[j]
    for oo,c in cur.items():
        if oo>=need: nx[oo]=nx.get(oo,0)+c
        nx[oo+1]=nx.get(oo+1,0)+c
    cur=nx; W[j]=sum(cur.values())
    if j%7==0:
        for oo,c in cur.items():
            if oo+1 in cur: assert cur[oo+1]*(oo-4)>=c*(j-oo-1); lem4+=1
    Lam=j+RMAX
    if Lam>LMAX or Lam<60: continue
    O=mo[Lam]; pat=tuple(O-mo[Lam-r] for r in range(RMAX+1))
    if pat not in cache: cache[pat]=Q.back(pat,RMAX)
    tab=cache[pat]; num=den=dlo=0; F=Q.FULL[RMAX]
    for oo,c in cur.items():
        h=O-oo; t=F if h<=0 else tab.get(h)
        if t: num+=c*t[2]; den+=c*t[1]; dlo+=c*t[0]
    res[Lam]=(num,den,dlo)
print("Lemma 4 rechecked on",lem4,"pairs")
T=Fraction(27001,200000)
for a,b in [(100,199),(200,499),(500,999),(1000,3003),(3004,4999),(5000,7999),(8000,LMAX)]:
    if b>LMAX: b=LMAX
    if a>b: break
    us=[(Fraction(res[L][0],res[L][1]),L) for L in range(a,b+1)]
    hi=[Fraction(18*res[L][1],W[L]) for L in range(a,b+1)]; lo=[Fraction(18*res[L][2],W[L]) for L in range(a,b+1)]
    cn=[Fraction(18*res[L][0],W[L]) for L in range(a,b+1)]
    print("Lam %d..%d: u min %.4f (at %d) max %.4f mean %.4f | share u>27001/200000: %.4f, u>=0.26626: %.4f | 18|Z|/W <= %.4f..%.4f, >= %.4f..%.4f | 18*cert/W >= %.4f..%.4f"%(a,b,min(us)[0],min(us)[1],max(us)[0],sum(float(u) for u,_ in us)/len(us),sum(u>T for u,_ in us)/len(us),sum(u>=Fraction(26626,100000) for u,_ in us)/len(us),min(hi),max(hi),min(lo),max(lo),min(cn),max(cn)))
bad=[L for L in res if Fraction(res[L][0],res[L][1])<=T]; print("largest Lam with u <= 27001/200000:",max(bad) if bad else None)
bad=[L for L in res if Fraction(res[L][0],res[L][1])<Fraction(13125,100000)]; print("largest Lam with u < 0.13125:",max(bad) if bad else None)
