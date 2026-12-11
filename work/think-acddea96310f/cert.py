#!/usr/bin/env python3
"""Independent replay of the seven certificates (no search code imported). Reads g*_cap.out."""
import re,sys,glob,os
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,s):
    for _ in range(s): x=T(x)
    return x
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def cls1(c):
    if c%288==244: return ('224',v2(56+72*(c//288)))
    if c%144==91: return ('303',v2(3*c-1))
    if c%288==82: return ('314',v2(46+162*(c//288)))
    return None
def level(c):
    r,h=cls1(c)
    if r=='224': return 128 if (c//288)%12==9 else 81
    if r=='303': return 122 if (c//144)%8==5 else 81
    return 16384 if h==2 else (384 if (c//288)%4==3 else 243)
M=2097152; K=3000
d=os.path.dirname(os.path.abspath(__file__))
txt="".join(open(f).read() for f in sorted(glob.glob(d+"/g*_cap.out")))
blocks=re.split(r"(?m)^row ",txt)[1:]
for b in blocks:
    if "CLOSED" not in b.splitlines()[0]: continue
    row,h=re.match(r"(\d+) height (\d+)",b).groups(); h=int(h)
    Ba,Bb=map(int,re.search(r"B=(\d+)\+(\d+)k",b).groups())
    m=re.search(r"B: T\^(\d+)\(B\)=(\d+)\+(\d+)k ; T\^(\d+)\(9B-1\)=(\d+)\+(\d+)k",b)
    sl,la,lb,su,ua,ub=map(int,m.groups())
    hs=[tuple(map(int,x)) for x in re.findall(r"c=(\d+)\+(\d+)k .*?T\^(\d+)\(c\)=(\d+)\+(\d+)k ; T\^(\d+)\(9c-1\)=(\d+)\+(\d+)k",b)]
    # chain of affine endpoints: caller lower, helper arms..., caller upper must be connected
    ends={ (la,lb) }
    todo=list(hs); 
    while todo:
        prog=False
        for x in list(todo):
            lo=(x[3],x[4]); up=(x[6],x[7])
            if lo in ends or up in ends: ends|={lo,up}; todo.remove(x); prog=True
        if not prog: break
    assert not todo and (ua,ub) in ends,(row,h)
    maxr=0
    for k in range(K):
        B=Ba+Bb*k
        assert cls1(B)==(row,h) and B%9==1
        assert it(B,sl)==la+lb*k and it(9*B-1,su)==ua+ub*k
        for (a,bb,s1,a1,b1,s2,a2,b2) in hs:
            c=a+bb*k
            assert c%9==1 and cls1(c) is not None
            r,hh=cls1(c)
            assert hh<=7, (r,hh)
            assert it(c,s1)==a1+b1*k and it(9*c-1,s2)==a2+b2*k
            assert level(c)*c<M*B
            maxr=max(maxr,level(c)*c/B)
    # all-k price: level bound by class max, slope and constant
    for (a,bb,*_) in hs:
        lv=max(level(a+bb*k) for k in range(K))
        assert lv*bb<=M*Bb and lv*a<M*Ba
    print(f"row {row} height {h}: OK, {len(hs)} helpers, B={Ba}+{Bb}k, k<{K}, max level*c/B = {maxr:.0f} < {M}; helper classes {sorted({cls1(x[0]) for x in hs})}")
