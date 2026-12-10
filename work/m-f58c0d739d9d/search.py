# Time-boxed bidirectional BFS for the common-centre route of n-b8ef501f28 at ternary height b,
# stripping s<=b inverse odd steps. Arms: x=2^s Q-1, y=4*2^s Q-1 with T=3^s Q, v3(T)=b exactly.
import sys,time
from math import gcd
m9=((36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280))
joint=m9+((288,244),(288,28))
def free(b,s): return all((b-r)%gcd(s,m)!=0 for m,r in joint)
def nbrs(z,B,cap):
    b,s=z
    if b%2==0 and s%2==0: yield 'H',(b//2,s//2)
    if 2*s<=cap: yield 'D',(2*b,2*s)
    if b%2==1 and s%2==0 and 3*s//2<=cap: yield 'O',((3*b+1)//2,3*s//2)
    if b%3==2 and s%3==0: yield 'I',((2*b-1)//3,2*s//3)
    if s%9==0:
        if b%9==1 and b<B[0] and s<=B[1] and free(b,s) and 9*s<=cap: yield 'G',(9*b-1,9*s)
        if b%9==8:
            c=((b+1)//9,s//9)
            if c[0]%9==1 and c[1]%9==0 and c[0]<B[0] and c[1]<=B[1] and free(*c): yield 'R',c
def setup(b,s,ph):
    m=3**b; r=(-1635*pow(2048,-1,m))%m
    k=(r+m*ph,3*m)
    if ((1635+2048*k[0])//m)%3==0: return None
    Q=((1635+2048*k[0])//3**s, 2048*k[1]//3**s)
    B=(4*(115+144*k[0]),576*k[1])
    return B,(2**s*Q[0]-1,2**s*Q[1]),(4*2**s*Q[0]-1,4*2**s*Q[1])
def bfs(start,B,cap,maxn,other=None):
    seen={start:''}; fr=[start]; d=0
    while fr and len(seen)<maxn:
        nx=[]
        for z in fr:
            w=seen[z]
            for l,t in nbrs(z,B,cap):
                if t[0]<=0 or t in seen: continue
                seen[t]=w+l; nx.append(t)
                if other is not None and t in other: return seen,t
        fr=nx; d+=1
    return seen,None
b=int(sys.argv[1]); maxn=int(sys.argv[2]); capf=int(sys.argv[3])
for s in [b]:
    for ph in (0,1,2):
        A=setup(b,s,ph)
        if not A: continue
        B,x,y=A; cap=capf*B[1]; t=time.time()
        sx,_=bfs(x,B,cap,maxn)
        sy,hit=bfs(y,B,cap,maxn,sx)
        print('b',b,'strip',s,'phase',ph,'|',len(sx),len(sy),'hit' if hit else 'none','%.0fs'%(time.time()-t),flush=True)
        if hit: print('  x',x,'y',y,'B',B,'meet',hit,'\n  lower',sx[hit],'\n  upper',sy[hit],flush=True)
