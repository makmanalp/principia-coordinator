#!/usr/bin/env python3
"""Per compare USE (row, letter index): does its parent fail at some negative member?
Screen j=-1..-J1, rescreen survivors to J2; for final survivors print parent class and a forced-merge identity
(first (i,j) with T^i(B)=T^j(9B-1), checked identical on positive and negative members)."""
import sys
sys.path.insert(0,'.')
from negflow import step, cyc, failing
J1=int(sys.argv[2]); J2=int(sys.argv[3])
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def parents(r,h,w,j):
    x=4*(r+h*j)+3; out=[]
    for i,ch in enumerate(w):
        y,g,par=step(x,ch); assert g,(r,h,i)
        if par is not None: out.append((i,par))
        x=y
    return out
tot=0; surv=[]
for line in open(sys.argv[1]):
    r,h,w=line.split()
    if 'G' not in w and 'R' not in w: continue
    r=int(r);h=int(h); dead=set(); idx=None
    for j in range(-1,-J1-1,-1):
        ps=parents(r,h,w,j); idx=[i for i,_ in ps]
        for i,p in ps:
            if i not in dead and failing(p): dead.add(i)
        if len(dead)==len(idx): break
    tot+=len(idx)
    for i in idx:
        if i not in dead: surv.append((r,h,w,i))
print('compare uses (row,letter):',tot,'never failing at j=-1..-%d:'%J1,len(surv))
fin=[]
for r,h,w,i in surv:
    f=None
    for j in range(-J1-1,-J2-1,-1):
        p=dict(parents(r,h,w,j))[i]
        if failing(p): f=j;break
    if f is None: fin.append((r,h,w,i))
print('never failing at j=-1..-%d:'%J2,len(fin))
def merge(B,lim=400):
    a=[B];b=[9*B-1]
    for _ in range(lim): a.append(T(a[-1])); b.append(T(b[-1]))
    pos={v:i for i,v in reversed(list(enumerate(a)))}
    for jj,v in enumerate(b):
        if v in pos: return (pos[v],jj)
    return None
for r,h,w,i in fin:
    p1=dict(parents(r,h,w,-1))[i]; p2=dict(parents(r,h,w,-2))[i]
    k1=(p1-10)//144; s=k1-(p2-10)//144; k0=k1+s
    ms=set()
    for j in list(range(-40,0))+list(range(1,41)):
        B=10+144*(k0+s*j); ms.add(merge(B))
    print(' row',r,h,'letter',i,w[i],'parent k = %d mod %d'%(k0%s,s),'factor',s,'merge (i,j) over 80 members of both signs:',ms)
