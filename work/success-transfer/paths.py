"""For each new source class (303@a, 314@a) and each n mod 9, a cheapest chain of ladder links
(from links_k54_o99.json) joining the two grades; prints helpers, their Bottom row/height and the
exact worst size ratio helper/source (as log2). Replays each chain exactly on random physical parents."""
import json, heapq, random, math, sys
L=json.load(open(sys.argv[1] if len(sys.argv)>1 else "rowlinks_k46_o99.json"))
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    v=0
    while x%2==0: x//=2; v+=1
    return v
def row(h):
    if h%288==244: return 224
    if h%144==91: return 303
    if h%288==82: return 314
def height(h):
    r=row(h)
    return v2((h-20)//4) if r==224 else v2(3*h-1) if r==303 else v2((9*h-2)//16)
def path(r,s,t,rows=(224,303,314),src=None):
    adj={}
    for key,v in L[str(r)].items():
        a,b,hr=map(int,key.split(','))
        if hr not in rows or (v[1]==20 and hr==224): continue
        adj.setdefault(a,[]).append((b,v)); adj.setdefault(b,[]).append((a,v))
    pq=[(-1,s,[])]; seen=set()
    while pq:
        d,x,p=heapq.heappop(pq)
        if x==t: return p
        if x in seen: continue
        seen.add(x)
        for y,v in adj.get(x,[]):
            if y not in seen: heapq.heappush(pq,(max(d,v[2]+v[3]*1.585),y,p+[(x,y,v)]))
    return None
random.seed(7)
def parents(rw,a,cnt=6):
    """random physical parents of row rw at exact height a: (B,n)"""
    out=[]
    while len(out)<cnt:
        if rw==303:
            m=2**(a-4); i=(-17*pow(27,-1,m))%m+m*random.randrange(0,10**6)
            x=272+432*i; B=91+144*i
        elif rw==314:
            m=2**(a-1); i=(-23*pow(81,-1,m))%m+m*random.randrange(0,10**6)
            x=46+162*i; B=82+288*i
        else:
            m=2**(a-3); i=(-7*pow(9,-1,m))%m+m*random.randrange(0,10**6)
            x=56+72*i; B=244+288*i
        if v2(x)!=a: continue
        out.append((B,x>>a))
    return out
import sys
ROWS=tuple(int(x) for x in sys.argv[2].split(',')) if len(sys.argv)>2 else (224,303,314)
print('helper rows allowed:',ROWS)
summary={}
for (rw,lo,hi,gap,off) in ((303,4,28,2,-1),(314,1,27,4,0)):
    for a in range(lo,hi+1):
        ps=parents(rw,a)
        cls={n%9 for B,n in ps}; assert len(cls)==1
        r=cls.pop()
        p=path(r,a+off,a+off+gap,ROWS)
        if p is None:
            continue
        worst=-99; hs=[]
        for (x,y,v) in p:
            cost,c,H,E,k,o,k2,o2,hr=v
            for B,n in ps:
                h=c+2**H*3**E*n
                assert h%9==1 and row(h)==hr and n%2==1
                # exact replay of the link at this physical n
                g1=H-k+2*E+2*o; g2=H-k2+2*E+4+2*o2
                u=h
                for _ in range(k): u=T(u)
                w=1+2**g1*n
                for _ in range(2*(E+o)): w=T(w)
                assert u==w
                u=9*h-1
                for _ in range(k2): u=T(u)
                w=1+2**g2*n
                for _ in range(2*(E+2+o2)): w=T(w)
                assert u==w and {g1,g2}=={x,y}
                worst=max(worst,math.log2(h/B))
            hs.append("X%d~X%d via %d+2^%d*3^%d*n (row %d ht %d)"%(x,y,c,H,E,hr,height(c+2**H*3**E*ps[0][1])))
        summary[(rw,a)]=hs
        print("%d@%d  n=%d mod 9: CHAIN len %d, max log2(helper/source)=%.2f :: %s"%(rw,a,r,len(p),worst,"; ".join(hs)))
