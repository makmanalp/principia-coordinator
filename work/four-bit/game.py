"""Closure game for the one-step link G(v): R(9v-1) -> R(27v-1), class-wide on v = v0 + 2^p t (t>=0).
Forms (A,B) mean A*t+B. Moves: T (shortcut step, when parity is class-wide), doubling 2^m, and
G at a helper g=(N+1)/9 < v (for every t): N -> 3N+2.  Exact integers."""
import sys
def orbit(A,B,maxlen=400):
    out=[(A,B)]
    while A%2==0 and len(out)<maxlen:
        if B%2==0: A,B=A//2,B//2
        else: A,B=3*A//2,(3*B+1)//2
        out.append((A,B))
        if A==0 and B in (1,2): break
    return out
def solve(v0,p,K,trace=False):
    """return None or a chain [(s,m,g-form),...] closing the class v0 mod 2^p with <=K helper calls"""
    M=1<<p
    goal=set(orbit(27*M,27*v0-1))
    start=(9*M,9*v0-1)
    frontier=[(start,())]
    seen={start}
    for lvl in range(K+1):
        nxt=[]
        for f,hist in frontier:
            orb=orbit(*f)
            for s,(A,B) in enumerate(orb):
                if (A,B) in goal: return hist+(('meet',s),)
            if lvl==K: continue
            for s,(A,B) in enumerate(orb):
                if B%3==0: continue
                m=0
                while (B<<m)%9!=8: m+=1
                for mm in (m,m+6):
                    NA,NB=A<<mm,B<<mm
                    if NA>9*M or NA+NB+1>=9*(M+v0): break   # g<v for every t>=1; t=0 is a base case
                    if NA%9: break
                    nf=(3*NA,3*NB+2)
                    if nf in seen: continue
                    seen.add(nf)
                    nxt.append((nf,hist+((s,mm,(NA//9,(NB+1)//9)),)))
        frontier=nxt
    return None
if __name__=="__main__":
    P=int(sys.argv[1]); K=int(sys.argv[2])
    closed={}   # minimal classes
    openc=[(1,1),(2,1)]  # v0 in {1,2} mod 2
    for p in range(1,P+1):
        new=[];still=[]
        for v0,_ in openc:
            r=solve(v0,p,K)
            if r is None: still.append(v0)
            else: new.append((v0,r))
        tot=sum(2.0**-q*len(c) for q,c in closed.items())
        closed[p]=new
        tot+=len(new)*2.0**-p
        k0=sum(1 for v,r in new if len(r)==1)
        print(f"p={p} new closed {len(new)} (direct merge {k0}) open {len(still)} closed share {tot:.5f}",flush=True)
        if p<=8 or len(new)<=12:
            for v,r in new[:12]:
                if len(r)>1: print("   v0=",v,"mod",1<<p,r)
        openc=[(v,0) for v in still]+[(v+(1<<p) if v+(1<<p)<=(2<<p) else v,0) for v in still]
        openc=[(v,0) for v in still]+[(v+(1<<p),0) for v in still]
