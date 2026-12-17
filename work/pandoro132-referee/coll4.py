# Pandoro132: multiplicity / exceptional-set test on the four collision cycles of n-5989881b7a (three lift levels)
from fractions import Fraction as Fr
from math import gcd, ceil
from itertools import combinations
def v2(n):
    v=0
    while n%2==0: n//=2; v+=1
    return v
def cycle(x0,c):
    xs=[x0]; es=[]
    x=x0
    while True:
        y=3*x+c; e=v2(y); es.append(e); x=y>>e
        if x==x0: break
        xs.append(x)
    return xs,es
def analyse(x0,c,levels=3):
    xs,es=cycle(x0,c); k=len(xs); s=sum(es); g=gcd(s,k); p,q=s//g,k//g; rho=Fr(s,k)
    A=[0]
    for e in es: A.append(A[-1]+e)
    D=[A[i]-i*rho for i in range(k)]
    r0=min(range(k),key=lambda i:D[i])      # rotate to the minimum
    xs=xs[r0:]+xs[:r0]; es=es[r0:]+es[:r0]
    A=[0]
    for e in es: A.append(A[-1]+e)
    D=[A[i]-i*rho for i in range(k)]; S=max(D)
    def cl(z): return -((-z.numerator)//z.denominator)
    u=[cl(i*rho)-i*rho for i in range(k+1)]
    b=[cl((i+1)*rho)-cl(i*rho) for i in range(k)]
    Ts=[t for t in range(q) if S+Fr(t,q)<levels]
    jt={t:min(j for j in range(q) if (j*p-t)%q==0) for t in Ts}
    y={}; f={}
    for t in Ts:
        for i in range(k):
            m=(i+jt[t])%k; im=i+jt[t]
            h=A[m]+ (s if im>=k else 0) - cl(im*rho)
            ff=2**(h+(1 if u[i]<Fr(t,q) else 0)); assert ff in (1,2,4,8)
            f[t,i]=ff; y[t,i]=ff*xs[m]
    for t in Ts:   # identity c_i y_{i+1} = 3 y_i + c f_i
        for i in range(k):
            assert 2**b[i]*y[t,(i+1)%k]==3*y[t,i]+c*f[t,i]
    out=[]; maxmult=1; exc_needed=0; bad_dates=0
    for i in range(k):
        vals={t:y[t,i] for t in Ts}
        rep={}
        for t1 in Ts:
            for t2 in Ts:
                if t1!=t2: rep.setdefault(vals[t1]-vals[t2],[]).append((t1,t2))
        mm=max(len(v) for v in rep.values()); maxmult=max(maxmult,mm)
        if mm>1:
            bad_dates+=1
            # smallest set of t to delete so the rest is Sidon at this date
            best=None
            for r in range(0,len(Ts)+1):
                for dele in combinations(Ts,r):
                    keep=[t for t in Ts if t not in dele]
                    ds=[vals[a]-vals[b2] for a in keep for b2 in keep if a!=b2]
                    if len(ds)==len(set(ds)): best=r; break
                if best is not None: break
            exc_needed=max(exc_needed,best)
    # one-date version: is there a date where all N are Sidon? (that is all the note's count needs)
    good_dates=k-bad_dates
    # two-level sub-family check
    T2=[t for t in Ts if S+Fr(t,q)<2]
    two_ok=all(len({y[a,i]-y[b2,i] for a in T2 for b2 in T2 if a!=b2})==len(T2)*(len(T2)-1) for i in range(k))
    return dict(c=c,k=k,s=s,S=str(S),N=len(Ts),N2=len(T2),max_mult=maxmult,dates_with_coincidence=bad_dates,
                sidon_dates=good_dates,max_deletions_per_date=exc_needed,two_level_sidon_all_dates=two_ok)
for x0,c in [(91,-1),(505,-19),(245,73),(1717,1777)]:
    print(analyse(x0,c))
