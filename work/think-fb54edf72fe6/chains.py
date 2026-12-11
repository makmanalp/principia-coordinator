# Descent chains of the transferred certificate for T_d, from the cycle minima; lists the gates used and which are false.
# usage: chains.py descent.tsv d n [n ...]
import sys
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
K=196609
def run(r,h,w):
    a,s=4*r+3,4*h; gates=[]
    for ch in w:
        m,dl,M,Dl=L[ch]; k0,k1=(a-dl)//m,s//m
        if ch in 'GR': gates.append((144*k0+10,144*k1))
        a,s=M*k0+Dl,M*k1
    return a,s,gates
tab={}
for l in open(sys.argv[1]):
    r,h,w=l.split(); tab.setdefault(int(h),{})[int(r)]=w
d=int(sys.argv[2])
def T(n): return n//2 if n%2==0 else (3*n+d)//2
def cyc(n):
    seen=[];x=n;S=set()
    while x not in S: S.add(x);seen.append(x);x=T(x)
    return min(seen[seen.index(x):])
def rowof(n):
    k=(n-3*d)//4
    for h,t in tab.items():
        r=(k*pow(d,-1,h))%h if h>1 else 0
        if r in t:
            J=(n-d*(4*r+3))//(4*h); assert d*(4*r+3)+4*h*J==n
            return r,h,J,t[r]
for n0 in map(int,sys.argv[3:]):
    n=n0; print(f'd={d} start {n0} (cycle {cyc(n0)})')
    for _ in range(60):
        if n%2==0: n//=2; continue
        if (n-d)%4==0:
            m=(3*n+d)//4
            if m>=n: print('   base (n = d mod 4, no drop):',n,'cycle',cyc(n)); break
            n=m; continue
        r,h,J,w=rowof(n); a,s,g=run(r,h,w); m=d*a+s*J
        gs=[(d*c+e*J) for c,e in g]
        info=[(p,cyc(p),cyc(9*p-d),'FALSE' if cyc(p)!=cyc(9*p-d) else 'ok') for p in gs]
        print(f'   {n} row ({r},{h}) J={J} -> {m} (cycle {cyc(m) if m>0 else None}); gates {info}')
        if not 0<m<n: print('   base (exceptional source)',n); break
        n=m
