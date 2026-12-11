#!/usr/bin/env python3
"""Independent replay of ternary leaves (shares no code with tern.py/split.py). usage: replay.py file.json [note.txt]"""
import sys, json, re, random
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def cheap7(b):
    if b%288==244 and (56+72*(b//288))%256!=0: return True
    if b%144==91 and (3*b-1)%128!=0 and b%1024!=795: return True
    if b%288==82 and (46+162*(b//288))%64!=0 and (56+216*(b//288))%128!=0 and (3*b-278)%2**22!=0: return True
    return False
def stopped(a,b):
    """run a+b*k forward while the parity is forced; return (a',b',word)"""
    w=''
    while b%2==0:
        if a%2: a,b,w=(3*a+1)//2,3*(b//2),w+'1'
        else: a,b,w=a//2,b//2,w+'0'
    return a,b,w
def check_stop(a,b,ks):
    sa,sb,w=stopped(a,b)
    for k in ks:
        x=a+b*k
        for ch in w:
            assert x%2==int(ch); x=T(x)
        assert x==sa+sb*k
    return (sa,sb)
random.seed(7)
KS=list(range(64))+[random.randrange(10**6) for _ in range(30)]+[random.randrange(10**30) for _ in range(10)]
leaves=json.load(open(sys.argv[1]))
worst=(0,None); ng=0; rows={}
for L in leaves:
    rr,m=L['r'],L['m']; Ba=523+576*rr; Bb=576*m
    for k in KS:
        B=Ba+Bb*k; assert B%576==523 and (3*B-1)%64==32 and B%9==1
    X=check_stop(Ba,Bb,KS); Y=check_stop(9*Ba-1,9*Bb,KS)
    par={}
    def find(x):
        par.setdefault(x,x)
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for (a,b,cl) in L['gates']:
        ng+=1; rows[cl[0]]=rows.get(cl[0],0)+1
        assert a%9==1 and b%9==0 and a>0 and b>0
        # Cheap7 is periodic in k' with period dividing 2^23/gcd(b,2^23): once 288 | b the tests read c mod 2^13 (row 224), mod 2^12 and 2^22 (row 314)
        assert b%288==0
        g=1
        while b%(2*g)==0 and g<2**23: g*=2
        per=2**23//g; assert per<=4096,per
        for k in list(range(per))+KS:
            c=a+b*k
            assert cheap7(c), (rr,m,a,b,k)
            assert c%144!=91            # not in row 303 at any height
            assert c%288 in (244,82)
        # price: c <= 2^34 B uniformly, and exact worst ratio ceil
        assert a<=2**34*Ba and b<=2**34*Bb
        q=max(-(-a//Ba),-(-b//Bb))
        if q>worst[0]: worst=(q,(rr,m,a,b))
        lo=check_stop(a,b,KS); up=check_stop(9*a-1,9*b,KS)
        ra,rb=find(lo),find(up)
        if ra!=rb: par[ra]=rb
    assert find(X)==find(Y),(rr,m)
    # negative test: dropping any single gate must disconnect (minimality)
    for i in range(len(L['gates'])):
        par={}
        for j,(a,b,cl) in enumerate(L['gates']):
            if j==i: continue
            ra,rb=find(stopped(a,b)[:2]),find(stopped(9*a-1,9*b)[:2])
            if ra!=rb: par[ra]=rb
        assert find(X)!=find(Y)
print("replay OK:",len(leaves),"leaves,",ng,"gates, by row",rows,"worst ceil ratio",worst)
# coverage / disjointness
if len(sys.argv)>2:
    txt=open(sys.argv[2]).read()
    old=[(int(r),int(d)) for r,d in re.findall(r'^- k≡(\d+) \(2\^(\d+)\):',txt,re.M)]
    print("old leaves parsed:",len(old))
    N=3*2**15; cov=[0]*N
    for r,d in old:
        for x in range(r,N,2**d): cov[x]+=1
    assert max(cov)<=1
    unc=sorted(x for x in range(2**15) if cov[x]==0); print("uncovered mod 2^15 by old leaves:",unc)
    for L in leaves:
        for x in range(L['r']%L['m'],N,L['m']):
            assert cov[x]==0,("overlap",L['r'],L['m'],x); cov[x]+=2
    print("new leaves disjoint from old and from each other:",max(cov)<=2,"; still uncovered mod 3*2^15:",[x for x in range(N) if cov[x]==0])
