# Positive control: T_d(x) = x/2 or (3x+d)/2, d = 1091. Exact integers.
# usage: model1091.py descent.tsv [N]
import sys
from math import gcd
d=1091; N=int(sys.argv[2]) if len(sys.argv)>2 else 6*10**6
def T(n): return n//2 if n%2==0 else (3*n+d)//2
lab=bytearray(N+1)   # 0 unknown, 1 = cycle 11 (A), 2 = cycle 77213 (C), 3 = cycle 1091 (M)
def cycmin(n):
    seen={};p=[];x=n
    while x not in seen: seen[x]=len(p);p.append(x);x=T(x)
    return min(p[seen[x]:])
code={11:1,77213:2,1091:3}
big={}
def L(n):
    path=[];x=n
    while True:
        if x<=N and lab[x]: c=lab[x];break
        if x>N and x in big: c=big[x];break
        path.append(x)
        if len(path)>5000: c=code[cycmin(x)];break
        x=T(x)
    for y in path:
        if y<=N: lab[y]=c
    return c
for c0,v in code.items():
    x=c0
    while True:
        if x<=N: lab[x]=v
        else: big[x]=v
        x=T(x)
        if x==c0:break
for n in range(1,N+1): L(n)
C=[n for n in range(1,N+1) if lab[n]==2]
print('N',N,'members of C (basin of 77213) <=N:',len(C),'first',C[:12])
print('members of M:',sum(1 for n in range(1,N+1) if lab[n]==3),'= N//d',N//d)
inv=pow(d,-1,576)
marks=[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]
def info(B):
    r=(B*inv)%576
    tier=5 if r%144==10 else 4 if r%144==46 else 3 if r%288==118 else 2 if r==568 else 1 if r==460 else 0
    free=all(r%m!=a for m,a in marks) and r%288!=28
    row='224' if r%288==244 else '303' if r%144==91 else '314' if r%288==82 else '-'
    h=None
    v2=lambda x:(x&-x).bit_length()-1
    if row=='303': h=v2(3*B-d)
    if row=='314': h=v2((9*B-2*d)//16)
    if row=='224': h=v2((B-20*d)//4)
    return dict(r576=r,adm=(r%9==1),tier=tier,free=free,row=row,height=h)
# failing Q: P(B) <-> P(9B-d)
fq=[]
for B in range(d//9+1,(N+d)//9+1):
    if gcd(B,d)!=1: continue
    if lab[B]!=lab[9*B-d]: fq.append(B)
print('failing Q(B): P(B)<->P(9B-d), 9B-d<=N:',len(fq))
for B in fq[:14]: print('  B',B,'labels',lab[B],lab[9*B-d],info(B))
print(' failing with adm (B = d mod 9):',[B for B in fq if info(B)['adm']][:12])
print(' failing in profile class B = 10d mod 144:',[B for B in fq if info(B)['r576']%144==10])
print(' failing on bottom rows:',[(B,info(B)['row'],info(B)['height'],info(B)['free']) for B in fq if info(B)['row']!='-'][:12])
# failing jumps P(y) <-> P(9y+2d): crest c = 4y+d = 3^g w
fj=[y for y in range(1,(N-2*d)//9+1) if gcd(y,d)==1 and lab[y]!=lab[9*y+2*d]]
print('failing jumps y, 9y+2d<=N:',len(fj))
for y in fj[:14]:
    c=4*y+d;g=0
    while c%3==0:c//=3;g+=1
    print('  y',y,'labels',lab[y],lab[9*y+2*d],'crest 4y+d =',4*y+d,'= 3^%d * %d'%(g,c),'crest mod 4 =',(4*y+d)%4)
print(' A->C jumps (y in A, 9y+2d in C):',[y for y in fj if lab[y]==1][:8])
# S_d membership of the failing profile gate(s)
Lt={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows=[]
for l in open(sys.argv[1]):
    r,h,w=l.split();r=int(r);h=int(h);a,s=4*r+3,4*h;g=[]
    for ch in w:
        m,dl,M,Dl=Lt[ch];k0,k1=(a-dl)//m,s//m
        if ch in 'GR': g.append((144*k0+10,144*k1))
        a,s=M*k0+Dl,M*k1
    rows.append((4*r+3,4*h,g,w))
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
for B in [b for b in fq if info(b)['r576']%144==10]:
    req=[]
    for A,S,g,w in rows:
        for c,e in g:
            if e>0 and (B-d*c)%e==0:
                J=(B-d*c)//e; n=d*A+S*J
                if n>0: req.append((n,drops(n),lab[n] if n<=N else L(n),w[:30]))
    req.sort()
    print('gate',B,'requested by sources (n, drops within bitlength, label):',req[:10],'count',len(req))
    print('   in S_d (some requesting source does not drop):',any(not x[1] for x in req))
