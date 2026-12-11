import sys
from collections import defaultdict
from fractions import Fraction
TMAX=36
info={1:(0,0)}; front=[1]
for t in range(1,TMAX+1):
    nf=[]
    for x in front:
        tt,o=info[x]
        y=2*x
        if y not in info: info[y]=(t,o); nf.append(y)
        if (2*x-1)%3==0:
            y=(2*x-1)//3
            if y%2==1 and y>1 and y not in info: info[y]=(t,o+1); nf.append(y)
    front=nf
pairs=[(c,)+info[c]+info[9*c-1] for c in info if 9*c-1 in info and c>1]
def bottom(b): return 224 if b%288==244 else 303 if b%144==91 else 314 if b%288==82 else 0
def members(row,a,cnt=24):
    out=[];n=1
    while len(out)<cnt:
        v=(1<<a)*n
        if row==303 and v%432==272: out.append(n)
        if row==314 and v%162==46: out.append(n)
        n+=2
    return out
BIG=27*(1<<20)*10**9
def Bof(row,a,N):
    v=(1<<a)*N
    return (v-272)//432*144+91 if row==303 else (v-46)//162*288+82
for row,tgt in ((303,lambda a:(a-1,a+1)),(314,lambda a:(a,a+4))):
    for a in range(8,24):
        ns=members(row,a)
        edges={}
        for (c,t1,o1,t2,o2) in pairs:
            smin=max(t1,t2)-1
            for e in range(0,9):
                for s in range(max(smin,1),a+14):
                    G1=s-t1+2*(e+o1); G2=s-t2+2*(e+2+o2)
                    if G1==G2 or max(G1,G2)>a+8 or min(G1,G2)<a-8: continue
                    ok=True; rows=set(); ratio=0
                    for n in ns:
                        N=n+BIG; d=c+(1<<s)*3**e*N
                        r=bottom(d)
                        if d%9!=1 or not r: ok=False;break
                        rows.add(r); ratio=max(ratio,Fraction(d,Bof(row,a,N)))
                    if ok:
                        k=(min(G1,G2),max(G1,G2))
                        if k not in edges or ratio<edges[k][0]: edges[k]=(ratio,c,s,e,sorted(rows))
        g0,g1=tgt(a)
        # minimax-ratio path (bottleneck): sort edges by ratio, union-find
        par={}
        def find(x):
            while par.setdefault(x,x)!=x: x=par[x]
            return x
        used=[];res=None
        for k,v in sorted(edges.items(),key=lambda kv:kv[1][0]):
            par[find(k[0])]=find(k[1]); used.append((k,v))
            if find(g0)==find(g1): res=v[0];break
        print(row,a,'target',g0,g1,'edges',len(edges),'bottleneck d/B=',float(res) if res else None,
              [(k,float(v[0]),v[1:]) for k,v in used if res][-3:] if res else sorted(edges)[:6])
