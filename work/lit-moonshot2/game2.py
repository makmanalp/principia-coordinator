"""Link game G(v): P(4v-1)->P(8v-1) on classes v = v0 + 2^p t, with BACK-TRACED helper sources
(Monks/Wirsching back-tracing): from any point of the current forward orbit walk the backward tree
(D: n->2n, R: n->(2n-1)/3 when integral class-wide) to a node n = 4g-1 with g < v for all t>=1,
then call G(g): continue from 8g-1 = 2n+1.  mode 'old' = Goober9's move set (D^m then R R), 'new' = any word.
Exact integer affine forms (A,B) = A t + B.  Usage: game2.py P K mode [maxD] [maxR]"""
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
def sources(A,B,M,v0,mode,maxD,maxR):
    """yield (word, (A',B')) with A'%4==0, B'%4==3, g=(n+1)/4 < v for t>=1"""
    res=[]
    if mode=='old':
        if B%3==0: return res
        m=0
        while (B<<m)%9!=8: m+=1
        for mm in (m,m+6):
            NA,NB=A<<mm,B<<mm
            if NA>9*M or NA+NB+1>=9*(M+v0) or NA%9: break
            res.append(('D'*mm+'RR',(4*NA//9,(4*NB-5)//9)))
        return res
    stack=[('',A,B,0,0)]; seen={(A,B)}
    while stack:
        w,a,b,nd,nr=stack.pop()
        if a%4==0 and b%4==3 and a<=4*M and a+b+1<4*(M+v0) and b>0:
            res.append((w,(a,b)))
        # R
        if nr<maxR and a%3==0 and (2*b-1)%3==0:
            s=(2*a//3,(2*b-1)//3)
            if s not in seen and s[1]>0:
                seen.add(s); stack.append((w+'R',s[0],s[1],nd,nr+1))
        if nd<maxD:
            s=(2*a,2*b)
            # prune: slope can only shrink by (2/3) per remaining factor of 3
            k=0;x=s[0]
            while x%3==0 and k<maxR-nr: x//=3;k+=1
            if x*2**k<=4*M and s not in seen:
                seen.add(s); stack.append((w+'D',s[0],s[1],nd+1,nr))
    return res
def solve(v0,p,K,mode,maxD=12,maxR=6):
    M=1<<p
    goal=set(orbit(8*M,8*v0-1))
    start=(4*M,4*v0-1)
    frontier=[(start,())]; seen={start}
    for lvl in range(K+1):
        nxt=[]
        for f,hist in frontier:
            orb=orbit(*f)
            for s,(A,B) in enumerate(orb):
                if (A,B) in goal: return hist+(('meet',s),)
            if lvl==K: continue
            for s,(A,B) in enumerate(orb):
                for w,(a,b) in sources(A,B,M,v0,mode,maxD,maxR):
                    nf=(2*a,2*b+1)
                    if nf in seen: continue
                    seen.add(nf); nxt.append((nf,hist+((s,w),)))
        frontier=nxt
    return None
def verify(v0,p,r,N=200):
    for t in range(N):
        v=v0+(t<<p); cur=4*v-1
        for s,w in r[:-1]:
            for _ in range(s): cur=T(cur)
            for ch in w:
                if ch=='D': cur*=2
                else:
                    assert (2*cur-1)%3==0; cur=(2*cur-1)//3
            assert cur%4==3
            g=(cur+1)//4
            assert g>0 and (g<v or t==0),(v0,p,t,g,v)
            cur=2*cur+1
        for _ in range(r[-1][1]): cur=T(cur)
        y=8*v-1; ok=False
        for _ in range(p+12):
            if y==cur: ok=True;break
            y=T(y)
        assert ok,(v0,p,t)
if __name__=="__main__":
    P=int(sys.argv[1]); K=int(sys.argv[2]); mode=sys.argv[3]
    maxD=int(sys.argv[4]) if len(sys.argv)>4 else 12
    maxR=int(sys.argv[5]) if len(sys.argv)>5 else 6
    openc=[1,2]; tot=0; toth=0; rows=[]; t0=time.time()
    for p in range(1,P+1):
        still=[];n=0;nd=0
        for v0 in openc:
            r=solve(v0,p,K,mode,maxD,maxR)
            if r is None: still.append(v0)
            else:
                verify(v0,p,r)
                n+=1; tot+=2.0**-p
                if len(r)>1: rows.append((p,v0,r)); toth+=2.0**-p
                else: nd+=1
        print(f"p={p} new {n} direct {nd} helper {n-nd} open {len(still)} share {tot:.5f} helper-share {toth:.5f} t={time.time()-t0:.0f}s",flush=True)
        openc=still+[v+(1<<p) for v in still]
    json.dump({"rows":rows,"open":openc,"P":P},open(f"res2_{mode}_P{P}_K{K}.json","w"))
