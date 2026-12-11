import sys,os
sys.path.insert(0,'.')
import quasi as Q
from fractions import Fraction
LMAX=3400
mo=[0]*(LMAX+2); o=0
for j in range(LMAX+2):
    while 3**o<2**j: o+=1
    mo[j]=o
cur={5:1}; rows={}
for j in range(7,LMAX+1):
    nx={}; need=mo[j]
    for oo,c in cur.items():
        if oo>=need: nx[oo]=nx.get(oo,0)+c
        nx[oo+1]=nx.get(oo+1,0)+c
    cur=nx
    if j>=2900: rows[j]=cur
for Lam in (3078,3100,3121,3150,3200,3300):
    W=sum(rows[Lam].values()); O=mo[Lam]
    for RM in (12,20,40,60):
        if RM>44:
            for r in range(45,RM+1):
                fl=(1<<(r-1))//9; Q.GMIN[r]=fl//6561*4825; Q.GMAX[r]=((fl+1)//6561+1)*4825; Q.FL[r]=fl; Q.FULL[r]=(fl,fl+1,Q.GMIN[r],Q.GMAX[r])
        pat=tuple(O-mo[Lam-r] for r in range(RM+1)); tab=Q.back(pat,RM); F=Q.FULL[RM]
        num=den=dlo=0
        for oo,c in rows[Lam-RM].items():
            h=O-oo; t=F if h<=0 else tab.get(h)
            if t: num+=c*t[2]; den+=c*t[1]; dlo+=c*t[0]
        print(Lam,"RM",RM,"num/(W/18) %.4f  Dhi/(W/18) %.4f  Dlo/(W/18) %.4f  u>=%.4f"%(18*num/W,18*den/W,18*dlo/W,num/den))
