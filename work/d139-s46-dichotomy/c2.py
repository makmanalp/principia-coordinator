# D(q): forward T-orbit of B(q)=2^63 q-5 falls below 2^40 q.  Exhaustive q=1..Q.
import sys
Q=int(sys.argv[1])
mx=0; arg=0; hist={}
for q in range(1,Q+1):
    n=(q<<63)-5; lim=q<<40; k=0
    while n>=lim:
        n = n>>1 if not n&1 else (3*n+1)>>1
        k+=1
        if k>100000: print("NO DESCENT",q); sys.exit(1)
    if k>mx: mx=k; arg=q
    b=k//50; hist[b]=hist.get(b,0)+1
print("Q",Q,"all descend; max steps",mx,"at q",arg)
print("hist(steps//50):",sorted(hist.items()))
