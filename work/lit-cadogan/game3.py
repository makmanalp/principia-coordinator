"""Cadogan transfer test.  Lambda(n): P(n) -> P(2n+1), n odd.  n=3 mod 4: G((n+1)/4).  n=1 mod 8: free merge.
n=5 mod 8: Cadogan's base link (3n+1 ~ 9n+4 form); n=5 mod 24 is a G-transport (R(n)=4g-1), n=13,21 mod 24 is NEW.
Phase L: link game on targets Lambda(M), M=8u+5, u in classes c mod 3*2^p with u%3!=0, helpers = G-calls below M
  plus Lambda-calls (n=5 mod 8) below M that are certified (cert mode) or all (all mode).
Phase G: game2's G-game (classes v mod 2^p) with the extra Lambda-call move.
Measure = lower arm value; every call is strictly below the target's lower arm for parameter >=1.
Usage: game3.py P K mode(none|cert|all)   none = game2 'new' exactly."""
import sys,json,time
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orbit(A,B,maxlen=400):
    out=[(A,B)]
    while A%2==0 and len(out)<maxlen:
        if B%2==0: A,B=A//2,B//2
        else: A,B=3*A//2,(3*B+1)//2
        out.append((A,B))
        if A==0 and B in (1,2): break
    return out
CL={}   # q -> set of closed Lambda classes c mod 3*2^q
def lam_ok(a,b,mode):
    if mode=='none': return False
    if a%8 or b%8!=5: return False
    if mode=='all': return True
    ua,ub=a//8,(b-5)//8
    if ub%3==0 and ua%3==0: return False   # G-transport: already a G-call via R
    for q,S in CL.items():
        m=3<<q
        if ua%m==0 and ub>=m and ub%m in S: return True
    return False
def sources(A,B,LA,LB,mode,maxD=12,maxR=6):
    res=[]; stack=[('',A,B,0,0)]; seen={(A,B)}
    while stack:
        w,a,b,nd,nr=stack.pop()
        if b>0 and a<=LA and a+b<LA+LB:
            if a%4==0 and b%4==3: res.append((w,(a,b)))
            elif lam_ok(a,b,mode): res.append((w+'L',(a,b)))
        if nr<maxR and a%3==0 and (2*b-1)%3==0:
            s=(2*a//3,(2*b-1)//3)
            if s not in seen and s[1]>0:
                seen.add(s); stack.append((w+'R',s[0],s[1],nd,nr+1))
        if nd<maxD:
            s=(2*a,2*b); k=0;x=s[0]
            while x%3==0 and k<maxR-nr: x//=3;k+=1
            if x*2**k<=LA and s not in seen:
                seen.add(s); stack.append((w+'D',s[0],s[1],nd+1,nr))
    return res
def solve(LA,LB,K,mode):
    goal=set(orbit(2*LA,2*LB+1)); start=(LA,LB)
    frontier=[(start,())]; seen={start}
    for lvl in range(K+1):
        nxt=[]
        for f,hist in frontier:
            orb=orbit(*f)
            for s,ab in enumerate(orb):
                if ab in goal: return hist+(('meet',s),)
            if lvl==K: continue
            for s,(A,B) in enumerate(orb):
                for w,(a,b) in sources(A,B,LA,LB,mode):
                    nf=(2*a,2*b+1)
                    if nf in seen: continue
                    seen.add(nf); nxt.append((nf,hist+((s,w),)))
        frontier=nxt
    return None
def lam_member(n):  # is Lambda(n) certified-closed for this exact n (cert mode replay check)
    u=(n-5)//8
    for q,S in CL.items():
        m=3<<q
        if u>=m and u%m in S: return True
    return False
def verify(LA,LB,r,mode,N=200):
    for t in range(N):
        lo=LA*t+LB; cur=lo
        for s,w in r[:-1]:
            for _ in range(s): cur=T(cur)
            for ch in w:
                if ch=='D': cur*=2
                elif ch=='R':
                    assert (2*cur-1)%3==0; cur=(2*cur-1)//3
            assert cur%2==1 and cur>0 and (cur<lo or t==0)
            if w.endswith('L'):
                assert cur%8==5
                if mode=='cert': assert cur%24!=5 and lam_member(cur),(cur)
            else: assert cur%4==3
            cur=2*cur+1
        for _ in range(r[-1][1]): cur=T(cur)
        y=2*lo+1; ok=False
        for _ in range(400):
            if y==cur: ok=True;break
            y=T(y)
        assert ok,(LA,LB,t)
def runL(P,K,mode,log):
    openc=[1,2]; tot=0.0
    for p in range(0,P+1):
        m=3<<p; still=[]; n=0; CL.setdefault(p,set())
        for c in openc:
            LA,LB=8*m,8*c+5
            r=solve(LA,LB,K,mode)
            if r is None: still.append(c)
            else:
                verify(LA,LB,r,mode); n+=1; tot+=1.0/m; CL[p].add(c)
        log(f"L p={p} closed {n} open {len(still)} share(of u) {tot:.5f}")
        openc=still+[c+m for c in still]
    return tot
def runG(P,K,mode,log):
    openc=[1,2]; tot=0.0; toth=0.0; out={}
    for p in range(1,P+1):
        M=1<<p; still=[]; n=0; nd=0; nl=0
        for v0 in openc:
            r=solve(4*M,4*v0-1,K,mode)
            if r is None: still.append(v0)
            else:
                verify(4*M,4*v0-1,r,mode); n+=1; tot+=2.0**-p
                if len(r)>1:
                    toth+=2.0**-p
                    if any(w.endswith('L') for s,w in r[:-1]): nl+=1
                else: nd+=1
        log(f"G p={p} new {n} direct {nd} helper {n-nd} usingL {nl} open {len(still)} share {tot:.5f} helper-share {toth:.5f}")
        out[p]=(tot,toth)
        openc=still+[v+(1<<p) for v in still]
    return out
if __name__=="__main__":
    P=int(sys.argv[1]); K=int(sys.argv[2]); mode=sys.argv[3]; PL=int(sys.argv[4]) if len(sys.argv)>4 else P
    t0=time.time()
    def log(s): print(f"{s} t={time.time()-t0:.0f}s",flush=True)
    if mode!='none': runL(PL,K,mode,log)
    runG(P,K,mode,log)
