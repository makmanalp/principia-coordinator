# 3x+q models on U_q={n>0, gcd(n,q)=1}: cycles, cycle equation, literal O/A-law failures, size lever.
import sys
from math import gcd, log2
from fractions import Fraction
def T(n,q): return n//2 if n%2==0 else (3*n+q)//2
def cyc_label(n,q,memo):
    path=[]; seen={}
    while n not in memo and n not in seen:
        seen[n]=len(path); path.append(n); n=T(n,q)
    if n in memo: lab=memo[n]
    else: lab=min(path[seen[n]:])
    for p in path: memo[p]=lab
    return lab
def cycles(q,N):
    memo={}; labs={}
    for n in range(1,N):
        if gcd(n,q)==1:
            l=cyc_label(n,q,memo); labs[l]=labs.get(l,0)+1
    return memo,labs
def word(m,q):
    w=[]; n=m
    while True:
        w.append(n%2); n=T(n,q)
        if n==m: return w
def cword(w):  # T^k(n) = (3^j n + q*c)/2^k
    c=0; k=0; j=0
    # iterate symbolic: n -> (3n+q)/2 or n/2 ; track numerator a*n + q*c over 2^k
    a=1
    for b in w:
        if b: a*=3; c=3*c+2**k; j+=1
        k+=1
    return k,j,c
if __name__=="__main__":
    QMAX=int(sys.argv[1]); N=int(sys.argv[2])
    one=[];multi=[]
    print("q | #cycles in U_q (n<N) | index of <2,3> | cycle minima | max over cycles of min/q | first literal-O failure (2k+1 vs 3k+2) | first literal-A failure (x vs 4x+1)")
    for q in range(5,QMAX,2):
        if q%3==0: continue
        memo,labs=cycles(q,N)
        # verify cycle equation
        for m in labs:
            w=word(m,q); k,j,c=cword(w)
            assert m*(2**k-3**j)==q*c, (q,m)
            assert Fraction(2**k,1) <= (3+Fraction(q,m))**j   # 2^{k/j} <= 3+1/x_min
        # subgroup index
        H={1}; fr=[1]
        while fr:
            x=fr.pop()
            for g in (2,3):
                y=x*g%q
                if y not in H: H.add(y); fr.append(y)
        phi=sum(1 for a in range(1,q) if gcd(a,q)==1)
        idx=phi//len(H)
        if len(labs)==1: one.append(q); continue
        fo=fa=None
        k=0
        while fo is None and 3*k+2<N:
            a,b=2*k+1,3*k+2
            if gcd(a,q)==1 and gcd(b,q)==1 and memo[a]!=memo[b]: fo=(a,b,memo[a],memo[b])
            k+=1
        x=1
        while fa is None and 4*x+1<N:
            a,b=x,4*x+1
            if gcd(a,q)==1 and gcd(b,q)==1 and memo[a]!=memo[b]: fa=(a,b,memo[a],memo[b])
            x+=2
        multi.append(q)
        mins=sorted(labs)
        print(q,len(labs),idx,mins[:6],"%.2f"%(max(mins)/q),fo,fa,sep=" | ")
    print("single-cycle q:",one)
    print("multi-cycle q count:",len(multi),"missing O-fail or A-fail: see None above")
