import sys, heapq, random
sys.path.insert(0,sys.argv[1])
from cells import status
def moves(x0,s,u0,M):
    nxt=[]
    if s%2==0:
        if x0%2==0: nxt.append((x0//2,s//2,'H'))
        else: nxt.append(((3*x0+1)//2,3*s//2,'O'))
    if s%3==0 and x0%3==2: nxt.append(((2*x0-1)//3,2*s//3,'I'))
    nxt.append((2*x0,2*s,'D'))
    if s%9==0 and x0%9==1 and status(x0,s)=='free' and x0<2*u0 and s<=2*M: nxt.append((9*x0-1,9*s,'G'))
    if s%81==0 and x0%81==8:
        c0=(x0+1)//9; cs=s//9
        if status(c0,cs)=='free' and c0<2*u0 and cs<=2*M: nxt.append((c0,cs,'R'))
    return nxt
def plain(start,u0,M,cap,smax=64,collect=None):
    """returns (word or None, exhausted?)  light gates only (as TriplingTowerForkRoute.pay), F=2, den=38"""
    seen={start}; heap=[(start[1],start[0],start[1],"")]; n=0
    while heap and n<cap:
        _,x0,s,w=heapq.heappop(heap); n+=1
        if x0>0 and 19*x0<u0 and 19*s<=M: return w,False
        if collect is not None: collect.append((x0,s,w))
        for y0,t,l in moves(x0,s,u0,M):
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); heapq.heappush(heap,(t,y0,t,w+l))
    return None, not heap
def fork(u0,M,cap,K,icap):
    nodes=[]; w,ex=plain((u0,M),u0,M,cap,collect=nodes)
    if w is not None: return 'plain',w
    for x0,s,pre in nodes[:K]:
        if x0%2==1 and s%2==0:
            a,_=plain(((x0-1)//2,s//2),u0,M,icap)
            if a is None: continue
            b,_=plain((2*x0+1,2*s),u0,M,icap)
            if b is not None: return 'fork',(pre,a,b)
    return None,ex
if __name__=="__main__":
    what=sys.argv[2]
    if what=='germ':   # cells around k* = -34/81 (u* = -13/9, T^3 u* = -1)
        for n in map(int,sys.argv[3:]):
            Mk=1<<n; k=(-34*pow(81,-1,Mk))%Mk; u0=59+144*k; M=144<<n
            w,ex=plain((u0,M),u0,M,400000,smax=64); f=fork(u0,M,3000,60,600)
            print(f"n={n} k={k} plain={'OPEN' if w is None else w} exhausted={ex} fork={f[0]}",flush=True)
    else:              # fork test on all cells of depth n
        n=int(sys.argv[3]); M=144<<n; c={'plain':0,'fork':0,None:0}; ex=[]
        ks=range(1<<n) if len(sys.argv)<5 else random.Random(5).sample(range(1<<n),int(sys.argv[4]))
        for k in ks:
            r=fork(59+144*k,M,1500,40,300); c[r[0]]+=1
            if r[0]=='fork' and len(ex)<3: ex.append((k,r[1]))
        print(n,c,ex)
