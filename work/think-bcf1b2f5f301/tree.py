#!/usr/bin/env python3
"""Row (3;1,3) u side, point (u2,u3)=(-13/9,-40): exact gate-free tree in coordinates (P,r)=(-x2,-x3).
slope = 9(r-P)/347. Backward moves D: z->2z, I: z->(2z+1)/3 (legal iff r=1 mod 3). usage: tree.py R0"""
import sys, time
from fractions import Fraction as F
sys.setrecursionlimit(10000)
R0=int(sys.argv[1])
CY={1,5,7,10,17,25,37,55,82,41,61,91,136,68,34}
def C(x): return x//2 if x%2==0 else (3*x-1)//2
# pass 1: max precycle value, max odd steps
t0=time.time(); Smax=0; Imax=0
for x in range(1,R0+1):
    v=x; i=0; n=0
    while v not in CY:
        if v>Smax: Smax=v
        if v&1: i+=1
        v=C(v); n+=1
        assert n<100000
    Imax=max(Imax,i)
print(f"R0={R0}: every x<=R0 reaches a 3x-1 cycle; max precycle value {Smax}, max odd steps {Imax}  [{time.time()-t0:.0f}s]",flush=True)
SL=F(Smax*9,347)
def leg(r): return (r.numerator-r.denominator)%3==0
# forward ray
P=F(13,9); r=F(40); lam=F(1); ray=[(P,r,lam,None)]
for j in range(1,400):
    if P.numerator%2==0: P,r,lam,via=P/2,r/2,lam/2,'D'      # forward H ; its inverse is D
    else: P,r,lam,via=(3*P-1)/2,(3*r-1)/2,lam*3/2,'I'       # forward O on z=-Z: Z->(3Z-1)/2 ; inverse I
    ray.append((P,r,lam,via))
ports={}; low=[]; cyc=[]; stats={}
def dfs(j,t,P,r,lam,pt,w):
    global maxpt
    if lam<=18: low.append((lam,j,w,P,r))
    if r.denominator==1:
        if r in CY: cyc.append((j,w,r,lam))
        ports.setdefault(int(r),[]).append((lam,P,j,w)); stats[j]=stats.get(j,0)+1
        maxpt[0]=max(maxpt[0],pt); return
    if j>NOPRUNE and lam*F(2,3)**(j-t)>SL: return
    dfs(j,t+1,2*P,2*r,2*lam,pt,w+'D')
    if leg(r): dfs(j,t+1,(2*P+1)/3,(2*r+1)/3,lam*2/3,pt*(1+1/(2*r)),w+'I')
NOPRUNE=14; J=0; res=[]
import math
G=1.0
for j in range(0,400):
    P,r,lam,via=ray[j]; maxpt=[F(1)]; n0=len(low)
    if j==0:
        ports.setdefault(40,[]).append((lam,P,0,'')); low.append((lam,0,'',P,r))
    else:
        low.append((lam,j,'',P,r)) if lam<=18 else None
        nxt=ray[j][3]   # move from ray[j] back to ray[j-1]
        if nxt!='D': dfs(j,1,2*P,2*r,2*lam,F(1),'D')
        if nxt!='I' and leg(r): dfs(j,1,(2*P+1)/3,(2*r+1)/3,lam*2/3,1+1/(2*r),'I')
    res.append((j,stats.get(j,0),float(maxpt[0])))
    if j>=70: J=j; break
print("subtree j: (ports kept, max transient product):",[(a,b,round(c,5)) for a,b,c in res])
print("ports kept total",sum(len(v) for v in ports.values()),"cyclic ports:",cyc)
print("transient/ray nodes with slope<=18:",len(low))
# pass 2: integer nodes with r<=R0 below a port
t0=time.time(); nodes=[]
for x in range(2,R0+1):
    v=x; k=0; i=0
    while v not in CY:
        if v in ports:
            for lam,Pp,j,w in ports[v]:
                l=lam*F(2**k,3**i)
                nodes.append((l,x,j,v,k,i))
        if v&1: i+=1
        v=C(v); k+=1
print(f"integer nodes with r<=R0: {len(nodes)} [{time.time()-t0:.0f}s]")
allow={}
for lam,j,w,P,r in low: allow[(lam,r)]=('trans',j,w)
for l,x,j,v,k,i in nodes:
    if l<=18: allow[(l,F(x))]=('int',j,v,k,i)
print("TOTAL distinct nodes with slope<=18 (transient + integer r<=R0):",len(allow))
print("  slope<=2:",sorted((str(l),str(r)) for (l,r) in allow if l<=2))
print("  min slope:",min(l for l,r in allow), " count slope<1/19:",sum(1 for l,r in allow if l*19<1))
print("  largest r among slope<=18 nodes:",max(r for l,r in allow), " max x/720 ratio needed product:",)
big=sorted(((float(r)/(40*float(l)),str(l),str(r)) for (l,r) in allow),reverse=True)[:5]
print("  largest products Pi=r/(40*lam) lower-bound style:",big)
# gates
BANNED=[(9216,4672),(4608,2368),(4608,3520),(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),
 (1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),
 (16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),(1024,64),(1024,704),(1024,192)]
def red(z,m):
    if m==1: return 0
    return z.numerator*pow(z.denominator,-1,m)%m
def charged(p,q):
    for m,rr in BANNED:
        a=1
        while m%(2*a)==0: a*=2
        b=m//a
        if red(p,a)==rr%a and red(q,b)==rr%b: return (m,rr)
    return None
g=[]; 
for (l,r),info in allow.items():
    p=F(347,9)*l-r; q=-r      # x2 = q + (u2-u3)*... : p = -(P) with P = r-347l/9
    if red(q,9)==1 and l<=2: g.append(('G',str(l),str(p),str(q),charged(p,q)))
    if red(q,81)==8 and l<=18: g.append(('R',str(l),str(p),str(q),charged((p+1)/9,(q+1)/9)))
print("gate candidates (letter, slope, x2, x3, banned class of helper or None=ADMITTED):")
for e in sorted(g): print("  ",e)
rho=max(F(x)/l for l,x,j,v,k,i in nodes); 
print("rho_max = max r/slope over integer nodes r<=R0:",float(rho)," ports kept: max r/slope",max(float(F(v)/lam) for v,L in ports.items() for lam,Pp,j,w in L))
print("number of integer nodes r<=R0 with slope<=18:",sum(1 for l,x,j,v,k,i in nodes if l<=18)," largest such r:",max(x for l,x,j,v,k,i in nodes if l<=18))
print("ports by subtree used by nodes r<=R0:",sorted({(j,v) for l,x,j,v,k,i in nodes})[:40])
# tail bound: first j with 1.5^(j-1)/G(j) > SL
Gv=1.0; 
for j in range(1,200):
    Gv*=1+1/(6*j+2)
    if j>=8 and 1.5**(j-1)/Gv>float(SL): print("analytic tail: for j>=",j,"all ports exceed Smax (G(j)=%.3f, SL=%.3g)"%(Gv,float(SL)),"; DFS ran to j=",J); break
thr=float(R0)/(18*max(float(rho),40*1.005))/1.125
print("needed product over values >R0: > %.4g ; I-steps needed >= %.3g"%(thr,(R0/3)*(thr**6-1)))
