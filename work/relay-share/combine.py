#!/usr/bin/env python3
"""Proved lower bounds (exact integers) vs the proxy Z = W(Lam)/18 for |rowZeroBand L|, Lam = L+3 = bits(4B-1).
T1: per class a mod 3^k:  #class in band >= max_R floor(2^(R-1)/3^(k+2)) * D_R(Lam-R).
T2 (class 881 mod 2187, both lower arms certified on a prefix of length ell, from arms.c output):
    >= max_R floor(2^(R-1)/3^9) * sum_o Gboth[o] * Cont_R(ell,o -> Lam-R).
usage: combine.py LMAX arms_out_file..."""
import sys
sys.argv,args=[sys.argv[0],sys.argv[1]],sys.argv[2:]
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import dp
from dp import W,D,mo,rows
from collections import Counter
nk=Counter(int(l.split()[2]) for l in list(open("../idea-scout/relay_classes.tsv"))[1:])
dens=sum(c*3.0**-k for k,c in nk.items())
print("classes by k:",sorted(nk.items()),"density %.4e"%dens)
def cont(ell,m,R):
    # number of ballot extensions from (ell,o) to length m with final 3^o >= 2^(m+R): dict o->count
    need=mo[m+R]; cur={o:1 for o in range(need,m+1)}
    for j in range(m,ell,-1):   # step from j-1 to j requires o_j >= mo[j]
        prev={}
        for o in range(0,j):
            c=0
            for b in (0,1):
                if o+b>=mo[j]: c+=cur.get(o+b,0)
            if c: prev[o]=c
        cur=prev
    return cur
G={}
for fn in args:
    ell=None; g={}
    for l in open(fn):
        f=l.split()
        if f[0]=="o": g[int(f[1])]=(int(f[3]),int(f[5]),int(f[7]),int(f[9]))
        if f[0]=="SUM": ell=int(f[2])
    G[ell]=g
for Lam in [64,128,256,512,1000,2000,3000]:
    if Lam>dp.LMAX: break
    Z=W[Lam]/18
    tot=0; best7=None
    for k,c in nk.items():
        b=max((( (2**(R-1))//3**(k+2))*D(R,Lam-R),R) for R in range(8,60) if Lam-R>=6)
        tot+=c*b[0]
        if k==7: best7=b
    line="Lam %d: T1 all classes / Z = %.3e (equidistributed value %.3e); class k=7: %.3e of Z (R=%d; equidistributed 3^-7=%.3e)"%(Lam,tot/Z,dens,best7[0]/Z,best7[1],3**-7.0)
    for ell,g in sorted(G.items()):
        best=(0,0)
        for R in (16,17,18,19,20):
            m=Lam-R
            if m<=ell: continue
            ct=cont(ell,m,R)
            v=((2**(R-1))//3**9)*sum(x[3]*ct.get(o,0) for o,x in g.items())
            vb=((2**(R-1))//3**9)*sum(x[0]*ct.get(o,0) for o,x in g.items())
            best=max(best,(v,R,vb))
        line+=" | T2 ell=%d: %.3e of Z (R=%d; share of T1-certified class members %.4f)"%(ell,best[0]/Z,best[1],best[0]/best[2] if best[0] else 0)
    print(line,flush=True)
