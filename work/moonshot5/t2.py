# T2: first-return renormalisation. Paths of the direct pair walk from the caller state (2,-1), x=B=82+288h (h even),
# that return to (2,-1) with x' = T^n(B) = 1 mod 9: then c = x' (after 5 more bits: c = 82 mod 288) is a caller
# with T^n(B)=c and T^n(9B-1)=9c-1 on a whole 2-adic cylinder of h.  slope of h->h' is 3^o/2^n.
import sys
def step(k,c,b):
    if c%2==0:
        return ((k,c//2) if b==0 else (k,(3*c+1-3**k)//2)), False
    if b==0: return (k+1,(3*c+1)//2), False
    if k>=1: return (k-1,(c-3**(k-1))//2), False
    return (1,(1-3*c)//2), True
N=int(sys.argv[1])
# key: (k,c,x mod 9, o, swapped) ; value: number of paths
cur={(2,-1,1,0,0):1}
forced=[0,1,0,1,1,1]
events=[]  # (n,o,xm9,count,swapped)
for n in range(1,N+1):
    nx={}
    for (k,c,xm,o,sw),m in cur.items():
        bits=(forced[n-1],) if n<=6 else (0,1)
        for b in bits:
            (k2,c2),s=step(k,c,b)
            if (k2,c2)==(0,0): continue
            ym=(pow(3,k,9)*xm+c)%9 if k<2 else (c)%9
            ypar=(b*(3**k)+c)%2
            xn=(xm*5)%9 if b==0 else ((3*xm+1)*5)%9
            yn=(ym*5)%9 if ypar==0 else ((3*ym+1)*5)%9
            o2=o+b; sw2=sw
            if s: xn=yn; sw2=1-sw; o2=-999  # after a swap the x-role is the other arm: slope bookkeeping not tracked
            key=(k2,c2,xn,o2,sw2); nx[key]=nx.get(key,0)+m
    cur=nx
    free=max(0,n-6)
    for (k,c,xm,o,sw),m in cur.items():
        if (k,c)==(2,-1):
            events.append((n,o,xm,m,sw))
    print(n,len(cur),flush=True) if n%4==0 else None
    if len(cur)>4_000_000: break
tot=0; good=0; contr=0
print("n o x'mod9 paths swapped measure contracting")
import math
for n,o,xm,m,sw in events:
    meas=m/2**max(0,n-6)
    tot+=meas
    c_ok = (xm==1)
    con = (o>=0 and 3**o<2**n)
    if c_ok: good+=meas
    if c_ok and con: contr+=meas
    if c_ok: print(n,o,xm,m,sw,f"{meas:.3e}",con)
print("returns to (2,-1): total measure",tot,"with x'=1 mod 9:",good,"contracting:",contr,"events",len(events))
