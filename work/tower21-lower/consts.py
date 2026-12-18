#!/usr/bin/env python3
"""Sorbet170: per-cell constants for SameCofactorCashTwentyOneLower (cells 23..61 that cash with no split)."""
import json
R=491007206725627; K=196609
S={23:24,24:25,27:33,28:34,29:34,31:32,32:34,37:10,38:28,39:21,40:30,41:22,42:23,43:15,44:16,45:21,46:46,47:16,48:17,51:20,52:30,53:13,54:12,55:11,56:15,57:16,58:16,59:15,60:16,61:39}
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
    mins=None
    for t in range(0,51):
        r=run(h+4+t,10+144*c,144*NM)
        if r and K*r[0]<=10+144*c and K*r[1]<=144*NM: mins=t;break
    assert ok and mins==s,(h,s,mins,ok)
    print(h,s,mins,ok)
    out[h]=(inv,wr,c,n,x,y)
json.dump(out,open('consts.json','w'))
