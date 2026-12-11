# For B in S (and S∩Residual4): where do the orbits of B and 9B-1 first merge, relative to B/K?
# exact integers. Reuses the S / test4 decoder of work/think-bd366b6c45d1/nat2.py.
import sys
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *   # rays, T, live_rows, test4
from math import log2
K=196609
KMAX=int(sys.argv[1])
def orbit(x):
    o=[x]
    while x!=1: x=T(x); o.append(x)
    return o
nS=0; nR4=0
st=dict(n=0,above=0,loB=0,loU=0, ratios=[], kst=[], ust=[])
ex=[]
for k in range(KMAX):
    B=10+144*k
    if not any(r[1] is None for r in live_rows(B)): continue
    nS+=1
    if test4(B)[0]: continue
    nR4+=1
    if B<K: continue
    a=orbit(B); b=orbit(9*B-1)
    sb={v:i for i,v in reversed(list(enumerate(b)))}
    for i,v in enumerate(a):
        if v in sb: break
    j=sb[v]
    # K-stopping clocks
    ka=next(i for i,x in enumerate(a) if K*x<=B)
    kb=next(i for i,x in enumerate(b) if K*x<=B)
    st['n']+=1
    if K*v>B:
        st['above']+=1
        if len(ex)<6: ex.append((B,v,i,j))
    st['ratios'].append(log2(B/v)); st['kst'].append(ka/B.bit_length()); st['ust'].append(kb/B.bit_length())
print("k<",KMAX,"S members",nS,"S∩R4",nR4,"with B>=K",st['n'])
print("merge point above B/K (direct merge before funding):",st['above'],ex)
import statistics as s
r=sorted(st['ratios'])
print("log2(B/merge value): min %.1f q10 %.1f median %.1f q90 %.1f max %.1f"%(r[0],r[len(r)//10],r[len(r)//2],r[9*len(r)//10],r[-1]))
for nm in('kst','ust'):
    r=sorted(st[nm]); print(nm,"K-drop clock / bitlength(B): min %.2f median %.2f q90 %.2f max %.2f"%(r[0],r[len(r)//2],r[9*len(r)//10],r[-1]))
