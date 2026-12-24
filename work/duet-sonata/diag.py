# p_j = P_{r<2^j}(T^j(r) even) ; A_j = sum_{r<2^j} T^j(r) ; tilted version. own code (Sonata)
import sys
J=int(sys.argv[1]); q=int(sys.argv[2]) if len(sys.argv)>2 else 3; d=int(sys.argv[3]) if len(sys.argv)>3 else 1
# c[r] = T^j(r) for r<2^j, L[r] = odd steps. Build level by level: r' = r + b*2^j : T^j(r') = c[r] + q^L b ; then one more step.
c=[0]; L=[0]
for j in range(0,J+1):
    n=1<<j
    ev=sum(1 for x in c if x%2==0)
    A=sum(c)
    tw=sum(q**l for x,l in zip(c,L) if x%2==0); tt=sum(q**l for l in L)
    print("j=%2d p_j=%.6f  A_j/4^j=%.6f  tilted P(even)=%.6f" % (j, ev/n, A/4.0**j if q==3 else 0, tw/tt), flush=True)
    if j==J: break
    nc=[0]*(2*n); nL=[0]*(2*n)
    for r in range(n):
        x=c[r]; l=L[r]; ql=q**l
        for b in (0,1):
            y=x+ql*b
            if y&1: nc[r+b*n]=(q*y+d)>>1; nL[r+b*n]=l+1
            else: nc[r+b*n]=y>>1; nL[r+b*n]=l
    c=nc; L=nL
