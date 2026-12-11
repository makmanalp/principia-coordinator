# one-helper census via the delta-automaton. usage: census1.py ROW J M
import sys
sys.path.insert(0,'../think-046038e8269f'); sys.path.insert(0,'.')
from price import coef_form, coef, T
from delta import step, Fr
ROW=sys.argv[1]; J=int(sys.argv[2]); M=int(sys.argv[3])
base={'224':(244,288),'303':(91,144),'314':(82,288)}[ROW]
# table: Phi -> list of (m, bits tuple, p, gamma)   gamma: 3^p n + gamma = 2^m T^m(n)
tab={}
def build(m,k,d,p,g,bits):
    tab.setdefault((k,d),[]).append((m,bits,p,g))
    if m==M: return
    build(m+1,*step(k,d,0),p,g,bits+(0,))
    build(m+1,*step(k,d,1),p+1,3*g+(1<<m),bits+(1,))
build(0,2,Fr(-1),0,0,())
print("table states",len(tab),flush=True)
RHO=int(sys.argv[4])
def crt9(r,j):  # smallest B = r mod 2^j, B = RHO mod 27
    while r%27!=RHO: r+=1<<j
    return r
found=[]  # (j, r mod 2^j, n-form)
closed=0.0
def itT(x,t):
    for _ in range(t): x=T(x)
    return x
def try_close(j,r,k,d,o,v0):
    # B = 2^j*9*z + B0 ; v = 3^(o+2) z + v0
    B0=crt9(r,j)
    v0=itT(B0,j)
    KB,ex=coef_form(j,3,B0) if j>=7 else (None,False)
    if not ex: return None
    best=None
    for (m,bits,p,g) in tab.get((k,d),()):
        if m>=j or p>o+3: continue
        num=(v0<<m)-g
        if num<=0 or num%3**p: continue
        n0=num//3**p
        if n0%9!=1: continue
        c=o+3-p  # n = 2^m 3^c z + n0
        if c<2 or m<7: continue
        Kn,_=coef_form(m,c,n0)
        # W(n)<W(B) for all z: Kn*(2^m 3^c z + n0) < KB*(2^j 9 z + B0)
        if not (Kn*(3**c<<m) <= KB*(27<<j) and Kn*n0<KB*B0): continue
        # exact replay at z=0,1
        for z in (0,1):
            B=B0+(27<<j)*z; n=n0+(3**c<<m)*z
            assert itT(n,m)==itT(B,j) and itT(9*n-1,m)==itT(9*B-1,j),(j,r,m,bits)
            assert coef(n)*n<coef(B)*B
        cand=(m,p,n0,c,Kn)
        if best is None or m<best[0]: best=cand
    return best
import collections
byj=collections.Counter()
def dfs(j,r,k,d,o):
    global closed
    if j>=7:
        b=try_close(j,r,k,d,o,None)
        if b:
            found.append((j,r,o,k,d)+b); closed+=2.0**-(j); byj[j]+=1; return
    if j==J: return
    # extend by bit j of B: parity of T^j(B) for both choices of bit
    for bit in (0,1):
        r2=r|(bit<<j)
        x=itT(r2,j)  # parity of T^j determined by r2 mod 2^(j+1)
        par=x&1
        k2,d2=step(k,d,par)
        dfs(j+1,r2,k2,d2,o+par)
r0,mod=base
i0=mod.bit_length()-1; i0=(mod//9).bit_length()-1
r=r0%(1<<i0)
# initial state after i0 steps
k,d,o=2,Fr(-1),0
x=r
for t in range(i0):
    par=x&1; k,d=step(k,d,par); o+=par; x=T(x)
dfs(i0,r,k,d,o)
tot=2.0**-i0
print("row",ROW,"J",J,"M",M,"cylinders",len(found),"share of row closed",closed/tot)
print(sorted(byj.items()))
with open(f"one_{ROW}_{RHO}_{J}.txt","w") as f:
    for t in found: f.write(' '.join(map(str,t))+'\n')
