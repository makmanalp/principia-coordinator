#!/usr/bin/env python3
"""Uniform (affine-in-cofactor) certificate search for row 303 height 4.
Caller B = 91+288 t (i=2t, 3B-1 = 16*(17+54 t)), target: B ~ 9B-1 (P-equivalence for every
shortcut-invariant P), through: free shortcut steps (forward/backward) valid for every t in the
class, bottom-parent moves c ~ 9c-1 (rows 224/303/314) with slope ratio <= thr, and the interval
(any form with 38*L*z < B joins ONE).  Forms are (a,b) meaning a+b*t', t'>=0."""
import sys
from fractions import Fraction as F
from collections import deque
def v2(n):
    n=abs(n); k=0
    while n and n%2==0: n//=2;k+=1
    return k if n else 10**9
def bottom_row(a,b):
    if b%9 or a%9!=1: return None
    if b%32==0 and a%32==20: return 224
    if b%16==0 and a%16==11: return 303
    if b%32==0 and a%32==18: return 314
    return None
def hclass(row,a,b):
    # height statistic: 224: v2(56+72k)=v2((c-20)/4) ; 303: v2(3c-1); 314: v2(46+162h) with c=82+288h
    if row==224: x=(a-20)//4; y=b//4
    elif row==303: x=3*a-1; y=3*b
    else: x=46+162*((a-82)//288) if (a-82)%288==0 and b%288==0 else None; y=162*(b//288) if b%288==0 else None
    if x is None: return (row,'?')
    return (row, v2(x)) if v2(x)<v2(y) else (row, '>=%d'%v2(y))
def search(A0,Bs,thr,L=1,cap=64,maxnodes=200000,want_path=False):
    """A0=(a,b) caller form. returns (ok, info)"""
    a0,b0=A0
    start=A0; goal=(9*a0-1,9*b0)
    ONE='ONE'
    par={start:None}
    dq=deque([start])
    def small(a,b): return 38*L*b<b0 and 38*L*a<a0 or (38*L*b==b0 and 38*L*a<a0)
    while dq:
        x=dq.popleft()
        if x==goal:
            break
        nb=[]
        if x==ONE:
            # ONE connects to goal-side only if goal side reaches ONE: handle by bidirectional trick below
            continue
        a,b=x
        if small(a,b): nb.append((ONE,('int',)))
        if b%2==0:
            nb.append((((a//2,b//2) if a%2==0 else ((3*a+1)//2,3*b//2)),('f',)))
        if 2*b<=cap*b0*9: 
            nb.append(((2*a,2*b),('d',)))
        if (2*a-1)%3==0 and (2*b)%3==0 and 2*a-1>0:
            nb.append((((2*a-1)//3,2*b//3),('o',)))
        r=bottom_row(a,b)
        if r and x!=start and (F(b,b0)<thr or (F(b,b0)==thr and thr!=1) or (b==b0 and a<a0 and thr>=1)):
            nb.append(((9*a-1,9*b),('B',r,a,b)))
        if b%81==0 and a%81==8:
            c=((a+1)//9,b//9); r=bottom_row(*c)
            if r and c!=start and (F(c[1],b0)<thr or (F(c[1],b0)==thr and thr!=1) or (c[1]==b0 and c[0]<a0 and thr>=1)):
                nb.append((c,('B',r,c[0],c[1])))
        for y,lab in nb:
            if y not in par:
                par[y]=(x,lab); dq.append(y)
        if len(par)>maxnodes: break
    def path(y):
        out=[]
        while par[y] is not None:
            x,lab=par[y]; out.append((lab,y)); y=x
        return out[::-1]
    if goal in par:
        return True, path(goal)
    if ONE in par:
        # need goal side to reach ONE too: search from goal
        ok,p2=search_to_one(goal,A0,thr,L,cap,maxnodes)
        if ok: return True, path(ONE)+[(('via ONE',),None)]+p2
    return False, len(par)
def search_to_one(start,A0,thr,L,cap,maxnodes):
    a0,b0=A0
    par={start:None}; dq=deque([start])
    def small(a,b): return (38*L*b<b0 and 38*L*a<a0) or (38*L*b==b0 and 38*L*a<a0)
    while dq:
        x=dq.popleft(); a,b=x
        if small(a,b):
            out=[]; y=x
            while par[y] is not None:
                p,lab=par[y]; out.append((lab,y)); y=p
            return True,out[::-1]
        nb=[]
        if b%2==0: nb.append((((a//2,b//2) if a%2==0 else ((3*a+1)//2,3*b//2)),('f',)))
        if 2*b<=cap*b0*9: nb.append(((2*a,2*b),('d',)))
        if (2*a-1)%3==0 and (2*b)%3==0 and 2*a-1>0: nb.append((((2*a-1)//3,2*b//3),('o',)))
        r=bottom_row(a,b)
        if r and (a,b)!=A0 and (F(b,b0)<thr or (F(b,b0)==thr and thr!=1) or (b==b0 and a<a0 and thr>=1)):
            nb.append(((9*a-1,9*b),('B',r,a,b)))
        if b%81==0 and a%81==8:
            c=((a+1)//9,b//9); r=bottom_row(*c)
            if r and c!=A0 and (F(c[1],b0)<thr or (F(c[1],b0)==thr and thr!=1) or (c[1]==b0 and c[0]<a0 and thr>=1)):
                nb.append((c,('B',r,c[0],c[1])))
        for y,lab in nb:
            if y not in par: par[y]=(x,lab); dq.append(y)
        if len(par)>maxnodes: break
    return False,None
def helpers(p,A0):
    return [(lab[1],hclass(lab[1],lab[2],lab[3]),str(F(lab[3],A0[1])),lab[2],lab[3]) for lab,_ in p if lab[0]=='B']
if __name__=='__main__':
    thr=F(sys.argv[1]); L=int(sys.argv[2]); S=int(sys.argv[3]); cap=int(sys.argv[4]) if len(sys.argv)>4 else 16
    # refine t = r + M t' by 2-adic splitting
    todo=[(0,1)]; 
    for s in range(S+1):
        nxt=[]; cov=0; kinds={}
        for r,M in todo:
            A0=(91+288*r,288*M)
            ok,info=search(A0,None,thr,L,cap,maxnodes=20000)
            if ok:
                cov+=1
                hs=helpers(info,A0); usesint=any(l[0][0]=='via ONE' for l in info)
                key=('int' if usesint else 'merge')+('+'+'+'.join(sorted(set('%d:%s@%s'%(h[0],h[1][1],h[2]) for h in hs))) if hs else '')
                kinds[key]=kinds.get(key,0)+1
                if s<=5: print('   class t=%d mod %d:'%(r,M),key)
            else: nxt+= [(r,2*M),(r+M,2*M)]
        print('depth',s,'classes',len(todo),'covered',cov,'open frac',len(nxt)/2/2**s if s else len(nxt)/2, dict(sorted(kinds.items(),key=lambda kv:-kv[1])[:12])); sys.stdout.flush()
        todo=nxt
        if not todo: break
    print('open classes at end (mod 2^%d): %d'%(S+1,len(todo)))
