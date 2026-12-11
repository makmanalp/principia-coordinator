"""Gate-free cofactor classes of a source row n(t)=n0+s*t  (exact affine arithmetic).
A node is a class t = a + M t', M=2^d (3-adic modulus fixed at 1), with the source affine form (n0+s a, s M).
Walk the source forward while its slope is even; after each step j with the form z still >= n (no drop),
search the backward tree of z symbolically (D: w->2w ; I: w->(2w-1)/3 when slope%3==0 and const%3==2)
for an affine y with slope_y < slope_n and y(0) < n(0), y(0)>0.  That is an ordinary meeting
T^i(y)=T^j(n) uniform on the class, with y<n for every t'>=0."""
import sys
from fractions import Fraction as Fr
def v(p,x):
    k=0
    while x%p==0: x//=p; k+=1
    return k
def back(zc,zs,nc,ns,imax,cap=16):
    # BFS over (const,slope); returns (i, word, yc, ys) or None
    front=[(zc,zs,"")]
    for i in range(1,imax+1):
        nf=[]
        for c,s,w in front:
            for mv in "DI":
                if mv=="D": c2,s2=2*c,2*s
                else:
                    if s%3 or c%3!=2: continue
                    c2,s2=(2*c-1)//3,2*s//3
                b=v(3,s2)
                if s2*2**b>=ns*3**b and not (s2<ns): 
                    # even using all remaining threes cannot get below slope_n
                    if s2*2**b>=ns*3**b: continue
                if s2>cap*ns: continue
                if s2<ns and 0<c2<nc: return (i,w+mv,c2,s2)
                nf.append((c2,s2,w+mv))
        front=nf
        if not front or len(front)>200000: break
    return None
def classify(nc,ns,imax):
    """source form (nc,ns): returns ('drop',j) / ('meet',j,i,word,yc,ys) / ('open',)"""
    c,s=nc,ns; j=0
    while s%2==0:
        if c%2==0: c,s=c//2,s//2
        else: c,s=(3*c+1)//2,3*s//2
        j+=1
        if s<ns or (s==ns and c<nc): return ('drop',j)
        r=back(c,s,nc,ns,imax)
        if r: return ('meet',j)+r
    return ('open',)
def run(n0,s,dmax,imax,show=6):
    from collections import Counter
    nodes=[(0,1)]; tot=Counter(); ex=[]
    for d in range(0,dmax+1):
        nxt=[]; cnt=Counter()
        for a,M in nodes:
            r=classify(n0+s*a,s*M,imax)
            cnt[r[0]]+=1
            if r[0]=='meet':
                ex.append((d,a,M)+r[1:])
            if r[0]=='open': nxt+= [(a,2*M),(a+M,2*M)]
        for k in ('drop','meet'): tot[k]+=Fr(cnt[k],2**d)
        print("d=%2d nodes=%6d drop=%6d meet=%6d open=%6d | cum drop=%.6f meet=%.6f open=%.6f"%(d,len(nodes),cnt['drop'],cnt['meet'],cnt['open'],tot['drop'],tot['meet'],1-tot['drop']-tot['meet']))
        nodes=nxt
    print("exact: drop",tot['drop'],"meet",tot['meet'])
    for e in ex[:show]: print("  meet class: d=%d t=%d mod %d j=%d i=%d word=%s y=%d+%d t'"%e)
    return ex,nodes
if __name__=="__main__":
    n0,s,dmax,imax=map(int,sys.argv[1:5])
    run(n0,s,dmax,imax)
