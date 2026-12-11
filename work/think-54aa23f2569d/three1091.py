# Failing admissible callbacks P(B) <-> P(9B-d), B = d mod 9, in the model d=1091, with the transported Three-rank data.
# classes are read on r = B * d^{-1} mod 576. usage: three1091.py X
import sys
d=1091; N=4*10**6; X=int(sys.argv[1])
def T(n): return n//2 if n%2==0 else (3*n+d)//2
lab=bytearray(N+1)
def cycmin(n):
    seen={};p=[];x=n
    while x not in seen: seen[x]=len(p);p.append(x);x=T(x)
    return min(p[seen[x]:])
code={11:1,77213:2,1091:3}
def L(n):
    path=[];x=n
    while True:
        if x<=N and lab[x]: c=lab[x];break
        path.append(x)
        if len(path)>20000: c=code[cycmin(x)];break
        x=T(x)
    for y in path:
        if y<=N: lab[y]=c
    return c
for c0,v in code.items():
    x=c0
    while True:
        if x<=N: lab[x]=v
        x=T(x)
        if x==c0:break
for n in range(1,N+1): L(n)
inv=pow(d,-1,576)
marks=[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]
W={5:24583*2308*3073*3641**2,4:2308*3073*3641**2,3:3073*3641**2,2:3641**2,1:3641,0:1}
v2=lambda x:(x&-x).bit_length()-1
def info(B):
    r=(B*inv)%576
    tier=5 if r%144==10 else 4 if r%144==46 else 3 if r%288==118 else 2 if r==568 else 1 if r==460 else 0
    free=all(r%m!=a for m,a in marks) and r%288!=28
    row='224' if r%288==244 else '303' if r%144==91 else '314' if r%288==82 else '-'
    h=None
    if row=='303': h=v2(3*B-d)
    if row=='314': h=v2((9*B-2*d)//16)
    if row=='224': h=v2((B-20*d)//4)
    rank=W[tier]*B if free else W[5]*152*B
    return r,tier,free,row,h,rank
tot=0;fails=[]
for B in range(d%9+9*((d//9)//9+1), X+1, 9):
    if B%d==0 or 9*B<=d: continue
    tot+=1
    if L(B)!=L(9*B-d): fails.append((B,)+info(B))
print('admissible B = d mod 9 up to',X,':',tot,'failing',len(fails))
fr=[f for f in fails if f[3]]
print('failing, Free:',len(fr),' first by size:',[(f[0],'tier',f[2],'row',f[4],'h',f[5]) for f in fr[:10]])
bt=[f for f in fails if f[4]!='-']
print('failing on bottom rows:',len(bt),[(f[0],'row',f[4],'height',f[5],'free',f[3]) for f in bt[:25]])
print('max height among failing bottom-row callbacks:',max((f[5] for f in bt),default=None))
m=min(fails,key=lambda f:f[6])
print('rank-minimal failing admissible callback:',m[0],'r576',m[1],'tier',m[2],'free',m[3],'row',m[4],'height',m[5],'rank',m[6],'labels',L(m[0]),L(9*m[0]-d))
fb=[f for f in fails if f[3] and f[4]!='-']
print('failing Free bottom callbacks (first 8 by rank):',[(f[0],f[4],f[5]) for f in sorted(fb,key=lambda f:f[6])[:8]])
