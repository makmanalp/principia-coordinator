# transfer.py descent.tsv scanfile [full]: exact SourceRule transfer test for typed 3x+d controls (n-31debc1ff9 conventions).
# Semantic criterion: SourceRule holds at a unit n>1 for every T_d-invariant label iff n is not the minimum of its
# component, or (n = m is a component minimum and) the components linked to that of m by the gates of m's own guarded
# requests include one containing a unit < m.  Stage 1: n* = d mod 4 -> no requests -> fails.  Stage 2: criterion at n*.
# Stage 3 (survivors): every word-exceptional source and every base value n = d mod 4, n <= d.
import sys
from math import gcd
K=196609
Lt={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
rows=[]; rays=set()
for l in open(sys.argv[1]):
    r,h,w=l.split(); r=int(r); h=int(h); a,s=4*r+3,4*h; forms=[(a,s)]; gates=[]
    for ch in w:
        m,dl,M,Dl=Lt[ch]; k0,k1=(a-dl)//m,s//m
        if ch in 'GR': gates.append((144*k0+10,144*k1)); rays.add((4*r+3,4*h,144*k0+10,144*k1))
        a,s=M*k0+Dl,M*k1; forms.append((a,s))
    rows.append((4*r+3,4*h,forms,gates))
rays=sorted(rays)
class Model:
    def __init__(s,d): s.d=d; s.memo={}; s.ref=s.cyc(1); s.mins={}
    def T(s,n): return n//2 if n%2==0 else (3*n+s.d)//2
    def cyc(s,n):
        memo=s.memo; path=[]; x=n; seen={}
        while x not in memo and x not in seen:
            seen[x]=len(path); path.append(x); x=s.T(x)
        c=memo[x] if x in memo else min(path[seen[x]:])
        for y in path: memo[y]=c
        if len(memo)>4*10**6: memo.clear()
        return c
    def compmin_below(s,c,m):
        """is there a unit y<m whose cycle is c?"""
        if c==s.ref: return True
        if c in s.mins: return s.mins[c]<m
        for y in range(1,m):
            if gcd(y,s.d)==1 and s.cyc(y)==c: s.mins[c]=y; return True
        s.mins[c]=m; return False
    def requests(s,n):
        d=s.d; out=set()
        for A,S,c,e in rays:
            if (n-d*A)%S==0:
                B=d*c+e*((n-d*A)//S)
                if B>0 and 9*B-d>0 and B<K*n: out.add(B)
        return sorted(out)
    def sourcerule_at_min(s,m):
        """m a component minimum >1: exact graph criterion with the gates of m's own guarded requests."""
        C=s.cyc(m); edges=[(s.cyc(B),s.cyc(9*B-s.d)) for B in s.requests(m)]
        cls={C}; ch=True
        while ch:
            ch=False
            for u,v in edges:
                if (u in cls)!=(v in cls): cls|={u,v}; ch=True
        return any(c!=C and s.compmin_below(c,m) for c in cls), len(edges)
    def exceptions(s):
        d=s.d; exc=set()
        thr=lambda c0,c1:(-d*c0)//c1+1
        for A,S,forms,gates in rows:
            a,s_=forms[-1]; Jmin=thr(A,S)
            ts=[thr(A-a,S-s_)]+[thr(x,y) for x,y in forms if y>0]+[thr(c,e) for c,e in gates]+[thr(K*A-c,K*S-e) for c,e in gates if K*S-e>0]
            for J in range(Jmin,max(ts)): exc.add(d*A+S*J)
        return sorted(e for e in exc if gcd(e,d)==1), [n for n in range(1,d+1) if (n-d)%4==0 and gcd(n,d)==1]
    def drops(s,n):
        x=n
        for i in range(10**5):
            x=s.T(x)
            if x<n: return True
            if x==n: return False
        return False
    def full(s):
        exc,low=s.exceptions(); fails=[]
        for e in sorted(set(exc)|set(low)):
            if e==1 or s.cyc(e)==s.ref or s.drops(e): continue
            if s.compmin_below(s.cyc(e),e): continue
            ok,nreq=s.sourcerule_at_min(e)
            if not ok: fails.append((e,s.cyc(e),nreq))
        return len(exc),len(low),fails
if __name__=='__main__':
    full=len(sys.argv)>3
    st={'mod4':0,'nstar_fail':0,'nstar_ok':0}; surv=[]
    for l in open(sys.argv[2]):
        d,ref,ns,flag,cm,_=map(int,l.split())
        if not ns: continue
        if flag: st['mod4']+=1; continue
        M=Model(d); ok,nreq=M.sourcerule_at_min(ns)
        if not ok: st['nstar_fail']+=1; continue
        st['nstar_ok']+=1; surv.append((d,ns))
        if full:
            ne,nl,fails=M.full()
            print(d,'n*',ns,'n*/d %.3f'%(ns/d),'exceptions',ne,'base',nl,'TRANSFER' if not fails else 'FAILS at',fails[:3],flush=True)
    print(st); print('survivors of stage 2:',len(surv),surv[:60])
