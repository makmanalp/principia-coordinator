#!/usr/bin/env python3
"""Pandoro152: per-cell constants for SameCofactorCashTwentyOneShallow (Lean-faithful run)."""
R=491007206725627; K=196609
S={62:14,63:5,64:6,65:8,66:8,67:9,68:9,69:4,70:27,71:2,72:4,73:1,74:5,75:1,76:3,77:0,79:0,80:2}
def run(n,a,d):
    for _ in range(n):
        if d%2: return None
        if a%2==0: a,d=a//2,d//2
        else: a,d=(3*a+1)//2,3*(d//2)
    return a,d
out={}
for h,s in S.items():
    M50=1<<50; a=pow(3,h-19); inv=pow(a,-1,M50); wr=(inv*R)%M50
    N=1<<h; NM=N*M50
    c=((N*wr-17)*pow(243,-1,NM))%NM
    assert (243*c+17)%NM==(N*wr)%NM
    n=h+4+s; x,y=run(n,10+144*c,144*NM)
    ok = K*x<=10+144*c and K*y<=144*NM and x>0
    # minimality of s
    mins=None
    for t in range(0,51):
        r=run(h+4+t,10+144*c,144*NM)
        if r and K*r[0]<=10+144*c and K*r[1]<=144*NM: mins=t;break
    print(h,s,mins,ok,inv,wr,c,x,y)
    out[h]=(inv,wr,c,n,x,y)
import json; json.dump(out,open('consts.json','w'))
