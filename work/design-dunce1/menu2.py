import sys
from collections import defaultdict
from fractions import Fraction
TMAX=46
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

import sys
print('pairs',len(pairs),file=sys.stderr)
def comp(row,a,anyd,g0,g1):
    ns=members(row,a); edges={}
    for (c,t1,o1,t2,o2) in pairs:
        if 2*o1-1>a+6 or 2*(o2+2)-1>a+6: continue
        smin=max(t1,t2)-1
        for e in range(0,7):
            for s in range(max(smin,1),a+26):
                G1=s-t1+2*(e+o1); G2=s-t2+2*(e+2+o2)
                if G1==G2 or max(G1,G2)>a+6 or min(G1,G2)<a-6: continue
                ok=True; rows=set(); ratio=0
                for n in ns:
                    N=n+BIG; d=c+(1<<s)*3**e*N
                    r=bottom(d)
                    if d%9!=1 or (not r and not anyd): ok=False;break
                    rows.add((r,d%576)); ratio=max(ratio,Fraction(d,Bof(row,a,N)))
                if ok:
                    k=(min(G1,G2),max(G1,G2))
                    if k not in edges or ratio<edges[k][0]: edges[k]=(ratio,c,s,e,sorted(rows)[:2])
    par={}
    def find(x):
        while par.setdefault(x,x)!=x: x=par[x]
        return x
    used=[];res=None
    for k,v in sorted(edges.items(),key=lambda kv:kv[1][0]):
        if find(k[0])!=find(k[1]):
            par[find(k[0])]=find(k[1]); used.append((k,v))
        if find(g0)==find(g1): res=v[0];break
    print(row,a,'anyd' if anyd else 'bottom','target',g0,g1,'edges',len(edges),'bottleneck',float(res) if res else None)
    if res:
        # extract path in tree 'used'
        adj=defaultdict(list)
        for k,v in used: adj[k[0]].append((k[1],v)); adj[k[1]].append((k[0],v))
        st=[(g0,[])];seen={g0}
        while st:
            x,p=st.pop()
            if x==g1:
                for a_,b_,v in p: print('   link',a_,b_,'d/B=%.3g'%float(v[0]),'c,s,e=',v[1:4],'row/mod576',v[4])
                break
            for y,v in adj[x]:
                if y not in seen: seen.add(y); st.append((y,p+[(x,y,v)]))
    else:
        print('   all edges:',sorted(edges))
for a in (22,21,20):
    for anyd in (False,True): comp(303,a,anyd,a-1,a+1)
for a in (21,20):
    for anyd in (False,True): comp(314,a,anyd,a,a+4)
