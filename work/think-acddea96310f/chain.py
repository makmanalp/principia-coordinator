#!/usr/bin/env python3
"""Print + replay the chain for grade g. usage: chain.py g Lmax omax slack"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import centres
from centres import term, bottom
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def terms(a,b):
    s=0
    while b%2==0:
        if a%2==0: a//=2; b//=2
        else: a=(3*a+1)//2; b=3*b//2
        s+=1
    return a,b,s
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def cls(a,b):
    hs=set()
    for k in range(64):
        c=a+b*k
        if c%288==244: hs.add(('224',v2(56+72*(c//288))))
        elif c%144==91: hs.add(('303',v2(3*c-1)))
        elif c%288==82: hs.add(('314',v2(46+162*(c//288))))
        else: hs.add(('NOTBOTTOM',0))
    return sorted(hs)
def replay(a,b,K=300):
    ta,tb,s=terms(a,b)
    for k in range(K):
        x=a+b*k
        for _ in range(s): x=T(x)
        assert x==ta+tb*k,(a,b,k)
    return ta,tb,s
g,Lmax,omax,slack=map(int,sys.argv[1:5])
centres.TREE=centres.tree(Lmax,omax)
r,path,nh,nu=centres.run(g,Lmax,omax,slack)
print(f"g={g}: row 303 height {g+1}; n = {nu}+54k; B = (1+2^{g+1} n)/3 = {(1+2**(g+1)*nu)//3}+{2**(g+1)*18}k")
Ba,Bb=(1+2**(g+1)*nu)//3,2**(g+1)*18
assert (1+2**(g+1)*nu)%3==0 and cls(Ba,Bb)==[('303',g+1)],cls(Ba,Bb)
print(" B lower terminal",replay(Ba,Bb)," 9B-1 terminal",replay(9*Ba-1,9*Bb))
print(" X=1+2^g n terminal",replay(1+2**g*nu,2**g*54)," Y terminal",replay(1+2**(g+2)*nu,2**(g+2)*54))
if r is None: print("OPEN"); sys.exit()
for (ratio,c0,L,o,E,A,lo,up) in path:
    a=c0+2**A*3**E*nu; b=2**A*3**E*54
    print(f" helper c={a}+{b}k (c0={c0},A={A},E={E}) class={cls(a,b)} sup c/B={b/Bb:.2f}")
    print("    lower: T^%d(c)=%d+%dk"%(replay(a,b)[2],*replay(a,b)[:2]),"  upper: T^%d(9c-1)=%d+%dk"%(replay(9*a-1,9*b)[2],*replay(9*a-1,9*b)[:2]))
