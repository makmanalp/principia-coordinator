# E1: left-end-free joins of the main-ray pair (B, n=4B-q), B = Val_q(L_c u ffft01), q=1: B=10+144j.
import sys, random
def T(n,q=1): return n//2 if n%2==0 else (3*n+q)//2
def inS_main(B):               # criterion of n-9cea713079 on the main ray: n=4B-1 has no drop below itself within size(n) steps
    n=4*B-1; x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
def free_join(B,q=1):
    # A-normal left-end-free reducts are L tau beta R (ternary block, then binary block); equal strings <=> equal value and equal symbol counts
    # <=> T^i(B)=T^(i+2)(n) with the same number of odd steps on both arms, i <= L = number of binary digits of bin(B).
    n=4*B-q; L=B.bit_length()-1
    x=B; y=n; ax=0; ay=0
    for _ in range(2):
        ay+=y&1; y=T(y,q)
    for i in range(1,L+1):
        ax+=x&1; x=T(x,q); ay+=y&1; y=T(y,q)
        if x==y and ax==ay: return i
    return None
def anymeet(B):
    n=4*B-1; a=set(); x=B
    while x!=1: a.add(x); x=T(x)
    a|={1,2}; y=n
    while y not in a: y=T(y)
    return y
if __name__=="__main__":
    lim=int(sys.argv[1]) if len(sys.argv)>1 else 1<<26
    mem=0; fj=0; tot=0; totfj=0; hist={}; big=0; cnt288=0
    j=1
    while 10+144*j<lim:
        B=10+144*j; tot+=1
        i=free_join(B)
        if i: totfj+=1
        if inS_main(B):
            mem+=1
            if B<2880010: cnt288+=1
            if i: fj+=1; hist[i]=hist.get(i,0)+1
            else:
                if anymeet(B)*196609>=B: big+=1
        j+=1
    print("main ray B<%d: all j: %d, with left-end-free join: %d (%.4f)"%(lim,tot,totfj,totfj/tot))
    print("members of S (main-ray criterion): %d (below 2880010: %d); with left-end-free join: %d (%.4f)"%(mem,cnt288,fj,fj/mem))
    print("join clock histogram among members:",sorted(hist.items()))
    print("members without left-end-free join whose merge value is still >= B/K:",big)
    # depth profile on random 64-bit j: share with left-end-free join at clock <= d
    rnd=random.Random(7); N=200000; c={}
    for _ in range(N):
        B=10+144*rnd.getrandbits(64); i=free_join(B)
        if i: c[i]=c.get(i,0)+1
    cum=0; row=[]
    for d in range(2,70):
        cum+=c.get(d,0)
        if d in (4,8,12,16,20,24,32,40,48,56,64,69): row.append((d,round(cum/N,4)))
    print("random 64-bit j, share joined left-end-free by clock d:",row)
