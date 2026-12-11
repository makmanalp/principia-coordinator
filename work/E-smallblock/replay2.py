#!/usr/bin/env python3
"""Brute-force check of quasi.py node bounds: for each Lam, DFS over ballot words (n built bit by bit), and for every
ballot prefix of length Lam-r (r in RS) compare the true counts of row-zero / certified row-zero ballot members of its cylinder
with the bounds (Dlo,Dhi,Clo,Chi) of quasi.back.  Also checks totals.   usage: replay2.py LMIN LMAX"""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import quasi as Q
sys.setrecursionlimit(10000)
cov=[int(c) for c in open(os.path.dirname(os.path.abspath(__file__))+"/covered.txt").read().strip()]
LMIN,LMAX=int(sys.argv[1]),int(sys.argv[2])
mo=[0]*(LMAX+2); o=0
for j in range(LMAX+2):
    while 3**o<2**j: o+=1
    mo[j]=o
for Lam in range(LMIN,LMAX+1):
    O=mo[Lam]; RS=[r for r in (4,6,8,10,12,14,Lam-7) if r<=Lam-7]
    tabs={r:Q.back(tuple(O-mo[Lam-i] for i in range(r+1)),r) for r in RS}
    stats={r:[0,0,0] for r in RS}  # nodes, violations, nodes h>0
    tot=[0,0]; slack={r:[0,0,0,0] for r in RS}
    def dfs(i,n,y,o):
        # prefix of length i, residue n mod 2^i, y = T^i(n), o ones
        if i==Lam:
            if n>>(Lam-1) and n%9==3: return (1,cov[((n-39)//576)%6561])
            return (0,0)
        D=C=0
        for letter in (0,1):
            if i<6 and letter!=(1,1,1,0,1,1)[i]: continue
            bit=letter^(y&1); n2=n+(bit<<i); y2=y+bit*3**o
            y3=(3*y2+1)>>1 if letter else y2>>1; o2=o+letter
            if o2<mo[i+1]: continue
            d,c=dfs(i+1,n2,y3,o2); D+=d; C+=c
        r=Lam-i
        if r in tabs:
            h=O-o; b=Q.FULL[r] if h<=0 else tabs[r][h]
            st=stats[r]; st[0]+=1; st[2]+=(h>0)
            if not (b[0]<=D<=b[1] and b[2]<=C<=b[3]): st[1]+=1
            s=slack[r]; s[0]+=b[1]; s[1]+=D; s[2]+=b[2]; s[3]+=C
        return (D,C)
    D,C=dfs(0,0,0,0)
    print("Lam",Lam,"Z",D,"Z in C",C,"(%.4f)"%(C/D if D else 0)," | ".join("r=%d nodes %d (h>0: %d) viol %d Dhi/D %.3f Clo/C %.3f u>=%.4f"%(r,stats[r][0],stats[r][2],stats[r][1],slack[r][0]/max(1,slack[r][1]),slack[r][2]/max(1,slack[r][3]),slack[r][2]/max(1,slack[r][0])) for r in RS))
    assert all(stats[r][1]==0 for r in RS)
