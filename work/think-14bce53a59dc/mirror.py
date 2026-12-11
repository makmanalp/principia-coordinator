# Uniform (z-independent) move game on affine forms x = 2^i 3^c z - d  (d>0), z%9==8.
# Moves (all exact identities, valid for every z):
#  F  forward T (needs i>=1): d even -> (i-1,c,d/2); d odd -> (i-1,c+1,(3d-1)/2)
#  E  backward even: (i+1,c,2d)                [T(x')=x]
#  O  backward odd (c>=1, d%3==1): (i+1,c-1,(2d+1)/3)   [T(x')=x, x' odd needs i+1>=1 ok]
#  N  nine-down (c>=4, d%81==73): (i,c-2,(d-1)/9)   [x = 9n-1, n%9==1]
#  U  nine-up (c>=2, d%9==8): (i,c+2,9d+1)          [x%9==1 -> 9x-1]
import heapq, sys
from math import log2
from gate import *
L3=log2(3)
def thr(row,a=483): return a+log2(ROWS[row][1])-log2(FEE)
KUNI=log2(2097152000*W5*152)
NINECAP=None
def moves(s):
    i,c,d=s
    if i>=1:
        yield ('F',(i-1,c,d//2) if d%2==0 else (i-1,c+1,(3*d-1)//2))
    yield ('E',(i+1,c,2*d))
    if c>=1 and d%3==1: yield ('O',(i+1,c-1,(2*d+1)//3))
    if c>=4 and d%81==73 and i+(c-2)*L3<=NINECAP: yield ('N',(i,c-2,(d-1)//9))
    if c>=2 and d%9==8 and i+c*L3<=NINECAP: yield ('U',(i,c+2,9*d+1))
def L(s): return s[0]+s[1]*L3
def search(start,goal,cap,maxnodes=400000):
    """best-first on L; states with L>cap pruned. returns path to first state with L<=goal"""
    pq=[(L(start),start)]; par={start:None}; n=0; best=(L(start),start)
    while pq and n<maxnodes:
        l,s=heapq.heappop(pq); n+=1
        if l<best[0]: best=(l,s)
        if l<=goal: break
        for m,t in moves(s):
            if t in par: continue
            lt=L(t)
            if lt>cap: continue
            par[t]=(s,m); heapq.heappush(pq,(lt,t))
    s=best[1]; path=[]
    while par[s] is not None:
        p,m=par[s]; path.append((m,s)); s=p
    return best,path[::-1],n
if __name__=="__main__":
    row=int(sys.argv[1]); arm=sys.argv[2]; a=int(sys.argv[3]) if len(sys.argv)>3 else 483
    D=ROWS[row][0]
    start=(a,0,D) if arm=="lower" else (a,2,9*D+1)
    g=thr(row,a)
    import mirror as _m
    NINECAP=a+log2(ROWS[row][1])-KUNI-0.001
    globals()['NINECAP']=NINECAP
    print("nine-move cap L(n)<=",NINECAP)
    print("start L",L(start),"goal",g)
    best,path,n=search(start,g,L(start)+float(sys.argv[4]) if len(sys.argv)>4 else L(start)+3)
    print("nodes",n,"best L",best[0],"state i,c",best[1][0],best[1][1],"d",best[1][2] if best[1][2]<10**12 else "big")
    w=''.join(m for m,_ in path)
    import re
    print("word (run-length):",' '.join(f"{k}{len(list(v))}" for k,v in __import__('itertools').groupby(w)), "len",len(w))
