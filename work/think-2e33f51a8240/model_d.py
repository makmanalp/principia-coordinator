# model_d.py descent.tsv d [Bscan]: typed 3x+d control (n-31debc1ff9 conventions), exact integers.
#  T_d(n) = n/2 or (3n+d)/2 on units gcd(n,d)=1; a d=1 affine form a+sJ becomes d*a+s*J (J signed).
#  Reports: reference cycle, n* (least unit outside the component of 1; searched up to NSEARCH), the exceptional
#  sources of the word replay (interval of J per row below the last monotone threshold), which exceptions are
#  not settled by "reaches the reference cycle" or "drops below itself", the guarded requests of n*, and the
#  least failing sparse parent B* (scan of B = 10d mod 144 upward from (n*+d)/9, at most Bscan gates).
import sys
from math import gcd
K=196609
Lt={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows=[]
for l in open(sys.argv[1]):
    r,h,w=l.split(); r=int(r); h=int(h); a,s=4*r+3,4*h; forms=[(a,s)]; gates=[]
    for ch in w:
        m,dl,M,Dl=Lt[ch]; k0,k1=(a-dl)//m,s//m
        if ch in 'GR': gates.append((144*k0+10,144*k1))
        a,s=M*k0+Dl,M*k1; forms.append((a,s))
    rows.append((4*r+3,4*h,forms,gates))
d=int(sys.argv[2]); BSCAN=int(sys.argv[3]) if len(sys.argv)>3 else 2*10**6
assert d%2 and d%3 and d>0
def T(n): return n//2 if n%2==0 else (3*n+d)//2
memo={}
def cyc(n):
    path=[]; x=n; seen={}
    while x not in memo and x not in seen:
        seen[x]=len(path); path.append(x); x=T(x)
    c=memo[x] if x in memo else min(path[seen[x]:])
    for y in path: memo[y]=c
    if len(memo)>3*10**6: memo.clear()
    return c
ref=cyc(1)
def thr(c0,c1):
    """least J with d*c0 + c1*J > 0 (c1>0)"""
    return (-d*c0)//c1+1
exc=[]; reqrays=[]; sig=None
for A,S,forms,gates in rows:
    a,s=forms[-1]
    Jmin=thr(A,S)
    ts=[thr(A-a,S-s)]+[thr(x,y) for x,y in forms if y>0]+[thr(c,e) for c,e in gates if e>0]+[thr(K*A-c,K*S-e) for c,e in gates if K*S-e>0]
    assert all(y>0 or x>0 for x,y in forms) and all(e>0 for c,e in gates) and all(K*S-e>0 or K*A-c>0 for c,e in gates) and S>s
    Jgood=max(ts+[Jmin])
    for J in range(Jmin,Jgood): exc.append(d*A+S*J)
    g0=d*A+S*Jgood
    if sig is None or g0<sig: sig=g0
    for c,e in gates: reqrays.append((A,S,c,e))
exc=sorted(set(exc))
low=[n for n in range(1,d+1) if (n-d)%4==0 and gcd(n,d)==1]
E=sorted(set(e for e in exc if gcd(e,d)==1)|set(low))
def drops(n,fuel=None):
    x=n; i=0
    while True:
        x=T(x); i+=1
        if x<n: return True
        if x==n or (fuel is not None and i>=fuel): return False
        if fuel is None and i>10**5: return cyc(n)!=cyc(n) or False
bad=[]
for e in E:
    if e==1 or cyc(e)==ref: continue
    if drops(e): continue
    bad.append((e,cyc(e)))
print(f'd={d} least non-exceptional source sigma={sig} ({sig/d:.4f} d) ref cycle min={ref}  word exceptions={len(exc)} (max {exc[-1] if exc else 0} = {exc[-1]/d if exc else 0:.1f} d)  base set={len(E)}  unsettled exceptions (nonreference, never drop):',bad[:10],len(bad))
# n*
ns=None
NSEARCH=int(sys.argv[4]) if len(sys.argv)>4 else 3*10**6
for n in range(3,NSEARCH,2):
    if gcd(n,d)!=1: continue
    if n>d and (n-d)%4==0: continue
    if cyc(n)!=ref: ns=n; break
print(' n* =',ns,'(n*/d = %.2f)'%(ns/d) if ns else '', 'cycle min',cyc(ns) if ns else None,' n* mod 4 = d mod 4:',(ns-d)%4==0 if ns else None,' n* exceptional:',ns in set(E) if ns else None)
if not ns: sys.exit()
def requests(n):
    out=[]
    for A,S,c,e in reqrays:
        if (n-d*A)%S==0:
            J=(n-d*A)//S; B=d*c+e*J
            if B>0 and 9*B-d>0 and B<K*n: out.append(B)
    return sorted(set(out))
rq=requests(ns); C=cyc(ns)
print(' guarded requests of n*:',len(rq),' split gates (one arm in the component of n*):',[(B,cyc(B)==C,cyc(9*B-d)==C) for B in rq if (cyc(B)==C)!=(cyc(9*B-d)==C)][:6])
# B*: least B = 10d mod 144, unit, 9B>d, with a guarded requesting source that survives its bit-length fuel, and cyc(B)!=cyc(9B-d)
def sources(B):
    out=[]
    for A,S,c,e in reqrays:
        if (B-d*c)%e==0:
            J=(B-d*c)//e; n=d*A+S*J
            if n>0 and B<K*n: out.append(n)
    return sorted(set(out))
def survives(n): return not drops(n,fuel=n.bit_length())
B0=(ns+d+8)//9; B=B0+((10*d-B0)%144); cnt=0; nfail=0
while cnt<BSCAN:
    cnt+=1
    if gcd(B,d)==1 and cyc(B)!=cyc(9*B-d):
        nfail+=1
        src=sources(B); sv=[n for n in src if survives(n)]
        if sv:
            print(f' B* = {B} (B*/d = {B/d:.1f}, B*/n* = {B/ns:.2f}); arms: cyc(B)={cyc(B)}, cyc(9B-d)={cyc(9*B-d)}; surviving sources {sv[:4]}; failing bare gates passed before it: {nfail-1}; gates scanned {cnt}')
            break
    B+=144
else: print(' no failing sparse parent found in',BSCAN,'gates from',B0,'; failing bare gates:',nfail)
