# Replay of the one-family certificate (descent.tsv: r h word) for T_d(n) = n/2 or (3n+d)/2, d coprime to 6.
# Letter (m,dl,M,Dl) for d=1 becomes (m, d*dl, M, d*Dl): a row acts on n = d(4r+3) + 4hJ, J any integer.
# usage: replay_d.py descent.tsv d [d ...]
import sys
from fractions import Fraction
from math import ceil, floor
K=196609
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
def run(r,h,w):
    a,s=4*r+3,4*h; forms=[(a,s)]; gates=[]
    for ch in w:
        m,dl,M,Dl=L[ch]
        assert a%m==dl and s%m==0
        k0,k1=(a-dl)//m,s//m
        if ch in 'GR': gates.append((144*k0+10,144*k1))
        a,s=M*k0+Dl,M*k1; forms.append((a,s))
    return forms,gates
rows=[]
for l in open(sys.argv[1]):
    r,h,w=l.split(); r=int(r); h=int(h)
    forms,gates=run(r,h,w)
    a,s=forms[-1]
    assert 0<a<4*r+3 and s<4*h          # d=1 leaf inequalities (strict contraction in every row)
    assert all(c<K*(4*r+3) and e<=K*4*h for c,e in gates)
    assert all(x>0 for x,_ in forms)
    rows.append((r,h,w,forms,gates))
print('rows',len(rows),'gate uses',sum(len(g) for *_,g in rows),'max 4h',max(4*h for _,h,*_ in rows))
def T(n,d): return n//2 if n%2==0 else (3*n+d)//2
def cyc(n,d,memo):
    """minimum of the cycle the T_d orbit of n>0 enters (exact; Brent-free: visited set)."""
    path=[]; x=n; seen=set()
    while x not in memo and x not in seen:
        seen.add(x); path.append(x); x=T(x,d)
        assert len(path)<10**6
    if x in memo: c=memo[x]
    else:
        i=path.index(x); c=min(path[i:])
    for y in path:
        if y<5*10**6: memo[y]=c
    return c
for d in map(int,sys.argv[2:]):
    assert d%2 and d%3
    memo={}
    exc=[]   # (n, row, J, reason, n')
    nsrc=0
    for r,h,w,forms,gates in rows:
        A,S=4*r+3,4*h; a,s=forms[-1]
        # positive sources n = d*A + S*J > 0  <=>  J > -d*A/S
        Jmin=floor(Fraction(-d*A,S))+1
        # beyond Jhi everything is monotone-good: need J>=0 (if d>0), n'>0, n-n'>0, all forms>0, parents>0 and <K n
        th=[Fraction(-d*a,s), Fraction(-d*(A-a),S-s)]
        th+= [Fraction(-d*x,y) for x,y in forms if y>0]
        th+= [Fraction(-d*c,e) for c,e in gates if e>0]
        th+= [Fraction(-d*(K*A-c),K*S-e) for c,e in gates if K*S-e>0]
        Jhi=max(0,max(floor(t) for t in th)+1)
        for J in range(Jmin,Jhi+1):
            n=d*A+S*J; assert n>0
            vals=[d*x+y*J for x,y in forms]; par=[d*c+e*J for c,e in gates]
            np_=vals[-1]
            reason=None
            if any(v<=0 for v in vals) : reason='nonpositive value'
            elif any(p<=0 for p in par): reason='nonpositive parent'
            elif np_==n: reason='fixed'
            elif np_>n: reason='rises'
            elif any(p>=K*n for p in par): reason='parent >= K n'
            if reason: exc.append((n,r,h,J,reason,np_,w))
            elif J==Jhi: pass
        # check at Jhi that all good (monotone from there on: all differences have nonneg slope in J)
        J=Jhi; n=d*A+S*J
        assert all(d*x+y*J>0 for x,y in forms) and all(0<d*c+e*J<K*n for c,e in gates) and 0<d*a+s*J<n,(d,r,h)
    exc.sort()
    from collections import Counter
    print(f'\n=== d={d}: exceptional sources (n = {3*d%4} mod 4) :',len(exc),Counter(e[4] for e in exc), 'largest',exc[-1][0] if exc else None)
    low=[n for n in range(1,abs(d)+1) if (n-d)%4==0 and (3*n+d)//4>=n]   # n = d mod 4 not dropping in two steps
    print(' n = d mod 4 with (3n+d)/4 >= n:',low)
    E=sorted(set([e[0] for e in exc]+low))
    cs=Counter(cyc(n,d,memo) for n in E)
    print(' base set size',len(E),' cycles (by minimum) met by the base set:',sorted(cs.items()))
    for e in exc[:12]: print('  ',e[:6],e[6][:40],'cycle',cyc(e[0],d,memo))
    # cycles seen at all among n < 2e5
    allc=Counter(cyc(n,d,memo) for n in range(1,200001))
    print(' cycles met by 1..2e5:',sorted(allc.items()))
    miss=sorted(set(allc)-set(cs))
    print(' cycles NOT represented in base set (must be cut by a false gate):',miss)
    # gates Q_d(B): label(B)=label(9B-d), B = 10d mod 144, B>0
    B0=(10*d)%144; tot=0;bad=[];bad_d=0
    for B in range(B0 if B0 else 144,10**6,144):
        tot+=1; c1,c2=cyc(B,d,memo),cyc(9*B-d,d,memo)
        if c1!=c2: bad.append((B,c1,c2))
    print(f' gates B={B0} mod 144 below 1e6: {tot}, cycle-label mismatches: {len(bad)} ({100*len(bad)/tot:.1f}%), first:',bad[:4])
    base=abs(d) if d>0 else 1
    bad1=[b for b in bad if (b[1]==base)!=(b[2]==base)]
    print(f'   mismatches for P = "ends in the cycle of {base}": {len(bad1)} ({100*len(bad1)/tot:.1f}%), first:',bad1[:3])
