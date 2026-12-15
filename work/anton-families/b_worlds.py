#!/usr/bin/env python3
# Task 2: real cycles of odd maps x->(3x+d)/2^e; do any meet the VARIABLE-ENDING hypotheses (g>=2, p>=16 | K, common first p-r gaps in every block,
# 1<=r<=p/16, endings not all equal) for SOME rotation? Then H vs q-p. Also report the smallest r/p over all block forms (p>=2) to show how near they come.
import sys
from fractions import Fraction
from a_worlds import cycles, gaps
from a_blocks import Hq
def blockinfo(w):
    K=len(w); out=[]
    for rot in range(K):
        ww=w[rot:]+w[:rot]
        for p in range(2,K//2+1):
            if K%p: continue
            g=K//p; bl=[ww[i*p:(i+1)*p] for i in range(g)]
            # largest common prefix length
            c=0
            while c<p and all(b[c]==bl[0][c] for b in bl): c+=1
            if c==p: continue          # all blocks equal -> periodic word, not distinct starts
            r=p-c
            H,q=0,0
            bs=[sum(b) for b in bl]; qq=Fraction(sum(bs),g); h=[Fraction(0)]
            for t in bs: h.append(h[-1]+t-qq)
            h=h[:g]; H=max(h)-min(h)
            out.append((r,p,g,rot,H,qq-p))
    return out
if __name__=="__main__":
    LIM=int(sys.argv[1])
    for d in map(int,sys.argv[2:]):
        cs=cycles(d,LIM); print(f"d={d}: {len(cs)} cycles with start<{LIM}; lengths {sorted(len(c) for c in cs)}")
        for cyc in cs:
            w=gaps(cyc,d); K=len(w); bi=blockinfo(w)
            q=[t for t in bi if t[1]>=16 and t[0]<=t[1]/16]
            best=min(bi,key=lambda t:(Fraction(t[0],t[1]),-t[1])) if bi else None
            line=f"  min={min(cyc)} K={K} N={sum(w)}: "
            if q:
                bad=[t for t in q if not t[4]>t[5]]
                tq=max(q,key=lambda t:t[4]-t[5])
                line+=f"QUALIFIES {len(q)} (rot,p,r) forms; H>q-p fails in {len(bad)}; e.g. r={tq[0]} p={tq[1]} g={tq[2]} H={float(tq[4]):.3f} q-p={float(tq[5]):.3f}; equality in {sum(1 for t in q if t[4]==t[5])}"
            else:
                line+="no qualifying form"
                if best: line+=f"; closest r/p={best[0]}/{best[1]} (g={best[2]}) H={float(best[4]):.2f} q-p={float(best[5]):.2f}"
            print(line)
