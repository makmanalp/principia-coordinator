#!/usr/bin/env python3
"""Row (3;1,3), u side: u = 59+144k, wallet B = 2u, finish 38y < 2u.
Cells: k mod 2^n  (u mod 144*2^n).  Exact integers. Node = (x0, s): x = x0 + s*t on the cell u = u0 + M*t, t>=0.
Modes: F = forward only (H,O); B = +I,D ; G = + gates G,R with permit/price.
Usage: cells.py n mode cap [sample]"""
import sys, heapq, random
from math import gcd
BANNED=[(9216,4672),(4608,2368),(4608,3520),
 (4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),
 (1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),
 (16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),
 (1024,64),(1024,704),(1024,192)]
def status(c0,cs):
    """'free' if c avoids every banned class on the whole cell, 'charged' if surely in one, None if undetermined"""
    und=False
    for m,r in BANNED:
        if cs%m==0:
            if c0%m==r: return 'charged'
        elif (r-c0)%gcd(cs,m)==0: und=True
    return None if und else 'free'
def search(u0,M,mode,cap,smax=64):
    start=(u0,M); seen={start}; heap=[(M,u0,M,"")]; n=0
    while heap and n<cap:
        _,x0,s,w=heapq.heappop(heap); n+=1
        if 19*x0<u0 and 19*s<=M: return w
        nxt=[]
        if s%2==0:
            if x0%2==0: nxt.append((x0//2,s//2,'H'))
            else: nxt.append(((3*x0+1)//2,3*s//2,'O'))
        if mode!='F':
            if s%3==0 and x0%3==2: nxt.append(((2*x0-1)//3,2*s//3,'I'))
            nxt.append((2*x0,2*s,'D'))
        if mode=='G':
            if s%9==0 and x0%9==1:
                st=status(x0,s)
                if st and ((st=='free' and x0<2*u0 and s<=2*M) or (st=='charged' and 152*x0<2*u0 and 152*s<=2*M)):
                    nxt.append((9*x0-1,9*s,'G'))
            if s%81==0 and x0%81==8:
                c0=(x0+1)//9; cs=s//9; st=status(c0,cs)
                if st and ((st=='free' and c0<2*u0 and cs<=2*M) or (st=='charged' and 152*c0<2*u0 and 152*cs<=2*M)):
                    nxt.append((c0,cs,'R'))
        for y0,t,l in nxt:
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); heapq.heappush(heap,(t,y0,t,w+l))
    return None
if __name__=="__main__":
    n=int(sys.argv[1]); mode=sys.argv[2]; cap=int(sys.argv[3]); samp=int(sys.argv[4]) if len(sys.argv)>4 else 0
    M=144<<n; ks=range(1<<n)
    if samp: random.seed(1); ks=random.sample(range(1<<n),samp)
    openc=[]; hs={}; used={}
    for k in ks:
        u0=59+144*k; w=search(u0,M,mode,cap)
        if w is None:
            openc.append(k); v=(27*u0-1)//8; h=((v+1)&-(v+1)).bit_length()-1; hs[h]=hs.get(h,0)+1
        else:
            key=''.join(sorted(set(w)&set('IDGR'))); used[key]=used.get(key,0)+1
    tot=len(list(ks)) if not samp else samp
    print(f"n={n} mode={mode} cap={cap} cells={tot} open={len(openc)} ({len(openc)/tot:.4f}) h-hist={dict(sorted(hs.items()))} closed-by-letters={used}")
