#!/usr/bin/env python3
"""Exact-integer replay of leaves dumped by lastline.c (independent of the C forms).
usage: replay.py a D leaves.txt [line|any]"""
import sys, re
a=int(sys.argv[1]); D=int(sys.argv[2]); fn=sys.argv[3]; line=(len(sys.argv)<5 or sys.argv[4]=='line')
def T(x): return x//2 if x%2==0 else (3*x+D)//2
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
ok={'MERGE':0,'PAIR':0,'CENTRE':0}; bad=0
for ln in open(fn):
    f=ln.split()
    ty,k,d,i,j,al,be=f[0],int(f[1]),int(f[2]),int(f[3]),int(f[4]),int(f[5]),int(f[6])
    for w in range(0,4):
        n=d+(w<<k)
        if n==0: continue
        m=3**a*n; y=1+m
        U=Tk(y,k); V=Tk(y+1,k)
        good = (U==al+3**(a+i)*w and V==be+3**(a+j)*w)
        if ty=='MERGE': good = good and U==V
        elif ty=='PAIR':
            p=int(f[7][2:]); s=int(f[8][2:]); mu,sg=re.match(r"m'=(\d+)\+(\d+)w",f[9]).groups()
            mp=int(mu)+int(sg)*w
            Y=mp+1 if s>0 else mp+2
            good = good and Tk(Y,p)==U and Tk(Y+s,p)==V and 0<=mp<m and (not line or mp%3**a==0)
        elif ty=='CENTRE':
            good = good and U in (1,2) and V in (1,2) if w==0 else good
        if not good: bad+=1; print("BAD",ln.strip(),"w=",w)
    ok[ty]+=1
print(fn, "leaves replayed:", ok, "failures:", bad)
