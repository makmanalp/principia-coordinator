import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import step, init
from fractions import Fraction
def run(n,e,J):
    """exact mass (within the cell, Haar in w) merged by extra clock j<=J; pruned: |s|<=J-j"""
    s,c,f=init(n,e)
    cur={step(s,c,f):1}   # forced first coin; weight in units 2^-(j-1)
    res={}
    merged=Fraction(0)
    for j in range(2,J+1):
        nxt={}
        for (s,c),m in cur.items():
            for xo in (0,1):
                st=step(s,c,xo)
                r=J-j; a=abs(st[0])
                if a>r: continue
                if abs(st[1])*2**a>=2**r*3**a: continue
                nxt[st]=nxt.get(st,0)+m
        if (0,0) in nxt:
            m=nxt.pop((0,0)); merged+=Fraction(m,2**(j-1)); res[j]=Fraction(m,2**(j-1))
        cur=nxt
        if not cur: break
    return res,len(cur)
if __name__=='__main__':
    J0=int(sys.argv[1])
    for n in range(int(sys.argv[2]),int(sys.argv[3])):
        for e in (0,1):
            res,sz=run(n,e,n+5+J0)
            first=min(res) if res else None
            tot=float(sum(res.values()))
            print('n',n,'e',e,'h',3+2*n+e,'s0',n+5,'J',n+5+J0,'first merge clock',first,'mass@first',res.get(first),'total<=J %.3e'%tot,'states',sz,flush=True)
