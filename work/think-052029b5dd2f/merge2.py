# random B=10+144k of a given bit size: S / Residual4 membership, merge point of the two arms vs B/K.
import sys,random
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *
from math import log2
K=196609
bits=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(bits)
def orbit(x):
    o=[x]
    while x!=1: x=T(x); o.append(x)
    return o
def row(B):
    a=orbit(B); b=orbit(9*B-1)
    sb={}
    for i,v in enumerate(b): sb.setdefault(v,i)
    for i,v in enumerate(a):
        if v in sb: break
    ka=next(i for i,x in enumerate(a) if K*x<=B); kb=next(i for i,x in enumerate(b) if K*x<=B)
    return v,i,sb[v],ka,kb
acc={}
tot=0
for _ in range(N):
    k=random.getrandbits(bits-8)|(1<<(bits-9)); B=10+144*k; tot+=1
    inS=any(r[1] is None for r in live_rows(B))
    key='notS'
    if inS: key='S&R4' if not test4(B)[0] else 'S-R4'
    if key=='notS' and tot%10: 
        acc.setdefault('cnt_notS',[0])[0]+=1; continue
    acc.setdefault(key,[]).append((B,)+row(B))
print("bits",bits,"sampled",tot)
for key,L in acc.items():
    if key=='cnt_notS': continue
    n=len(L); above=sum(1 for (B,v,i,j,ka,kb) in L if K*v>B)
    r=sorted(log2(B/v) for (B,v,i,j,ka,kb) in L)
    early=sum(1 for (B,v,i,j,ka,kb) in L if i<=ka and j<=kb and K*v>B)
    print(key,"n",n,"merge value > B/K:",above,"(%.3f)"%(above/n),
      "log2(B/merge) q10 %.1f med %.1f q90 %.1f"%(r[n//10],r[n//2],r[9*n//10]),
      "median K-drop clock/bits: lower %.2f upper %.2f"%(sorted(ka/bits for (B,v,i,j,ka,kb) in L)[n//2],sorted(kb/bits for (B,v,i,j,ka,kb) in L)[n//2]),
      "max K-drop clock/bits: lower %.2f upper %.2f"%(max(ka/bits for (B,v,i,j,ka,kb) in L),max(kb/bits for (B,v,i,j,ka,kb) in L)))
