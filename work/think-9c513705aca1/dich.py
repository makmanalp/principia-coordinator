# Exact check of the one-edge dichotomy (balanced affine class / unbalanced sporadic).
from fractions import Fraction as F
import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def orb(x,N):
    o=[x]
    for _ in range(N):
        if o[-1]==1: break
        o.append(T(o[-1]))
    return o
def first_meet(ox,oy):
    pos={}
    for k,v in enumerate(oy): pos.setdefault(v,k)
    for p,v in enumerate(ox):
        if v in pos: return p,pos[v]
    return None
def odds(o,n): return sum(1 for v in o[:n] if v%2)
def minodd(o,n):
    l=[v for v in o[:n] if v%2]; return min(l) if l else None
def analyse(c,B,N,kind):
    oc,ouc,oB,ouB=orb(c,N),orb(9*c-1,N),orb(B,N),orb(9*B-1,N)
    if kind=='cross': m1=first_meet(oc,ouB); m2=first_meet(ouc,oB); y1,y2=ouB,oB
    else: m1=first_meet(oc,oB); m2=first_meet(ouc,ouB); y1,y2=oB,ouB
    if not m1 or not m2: return None
    p,q=m1; pp,qq=m2
    o1,r1,o2,r2=odds(oc,p),odds(y1,q),odds(ouc,pp),odds(y2,qq)
    if kind=='cross': D=(o1-r1)-(o2-r2)-4; d=o1-r1-2
    else: D=(o1-r1)-(o2-r2); d=o1-r1
    E=(pp-qq)-(p-q); e=p-q
    ms=[x for x in (minodd(oc,p),minodd(y1,q),minodd(ouc,pp),minodd(y2,qq)) if x]
    m=min(ms) if ms else None
    return dict(p=p,q=q,pp=pp,qq=qq,D=D,E=E,d=d,e=e,m=m,N=max(p,q,pp,qq))
def holds(c,B,r,kind):
    def it(x,n):
        for _ in range(n): x=T(x)
        return x
    if kind=='cross': return it(c,r['p'])==it(9*B-1,r['q']) and it(9*c-1,r['pp'])==it(B,r['qq'])
    return it(c,r['p'])==it(B,r['q']) and it(9*c-1,r['pp'])==it(9*B-1,r['qq'])
def family_ok(c,B,r,kind):
    mu=max(r['q'],r['qq']); e,d=r['e'],r['d']
    dB=2**(mu+max(0,-e))*3**max(d,0); dc=2**(mu+max(e,0))*3**max(-d,0)
    return all(holds(c+dc*t,B+dB*t,r,kind) for t in (1,2,3,7,10**30+7))
A=int(sys.argv[1]); N=int(sys.argv[2])
st={}
viol=0
for kind in ('cross','par'):
    nb=nu=0; ex=[]
    for a in range(1,A):
        B=10+144*a
        for j in range(0,a):
            c=10+144*j
            r=analyse(c,B,N,kind)
            if not r: continue
            bal=(r['D']==0 and r['E']==0)
            fam=family_ok(c,B,r,kind)
            if bal!=fam: viol+=1; print('DICHOTOMY VIOLATION',kind,c,B,r)
            if bal: nb+=1; ex.append((c,B,r))
            else:
                nu+=1
                W=min(3**abs(r['D']),2**abs(r['E'])) if (r['D']*r['E']<0) else 1
                mm=min(c,r['m']) if r['m'] else c
                if mm>(F(4*r['N'],3)+F(1,2))*W: viol+=1; print('BOUND VIOLATION',kind,c,B,r)
    print(kind,'balanced',nb,'unbalanced',nu)
    for x in ex[:6]: print('  ',x)
print('violations',viol)
# Ray3447 class row 1
a0,j0=15986735,12461479
for s in (0,2,2+3**9*10):
    a=a0+3**16*s; j=j0+2**25*s
    print('ray row s=',s,analyse(10+144*j,10+144*a,60,'cross'))
