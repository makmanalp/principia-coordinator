# Failing profile gates B = 10d mod 144 (P(B) <-> P(9B-d)) up to X in the model d=1091, and which lie in S_d.
# usage: sgate.py descent.tsv X
import sys
d=1091; N=4*10**6; X=int(sys.argv[2])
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
B0=(10*d)%144
fails=[B for B in range(B0,X+1,144) if B%d and L(B)!=L(9*B-d)]
print('profile gates <=',X,':',(X-B0)//144+1,'failing:',len(fails),fails)
Lt={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
forms=[]
for l in open(sys.argv[1]):
    r,h,w=l.split();r=int(r);h=int(h);a,s=4*r+3,4*h
    for ch in w:
        m,dl,M,Dl=Lt[ch];k0,k1=(a-dl)//m,s//m
        if ch in 'GR': forms.append((144*k0+10,144*k1,4*r+3,4*h))
        a,s=M*k0+Dl,M*k1
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
for B in fails:
    req=[]
    for c,e,A,S in forms:
        if e>0 and (B-d*c)%e==0:
            J=(B-d*c)//e; n=d*A+S*J
            if n>0: req.append((n,'drops' if drops(n) else 'SURVIVES',L(n)))
    req.sort()
    print(' gate',B,'labels',L(B),L(9*B-d),'in S_d:',any(x[1]=='SURVIVES' for x in req),'requests:',req[:6],'count',len(req))
