import sys, math, statistics as st
def orb(n):
    d={}; i=0
    while True:
        d[n]=i
        if n==1: break
        n = n>>1 if n%2==0 else (3*n+1)>>1
        i+=1
    return d
def merge(a,b):
    d=orb(a); j=0
    while b not in d:
        b = b>>1 if b%2==0 else (3*b+1)>>1; j+=1
    return b,d[b],j
N=int(sys.argv[1]); base=int(sys.argv[2]) if len(sys.argv)>2 else 0
offs=[-1,1,-3,3,-5,5,-7,7,-17,17]
print("variant  n  med_log2m  frac(m>16)  frac(m>sqrtB) frac(m>B/100) med(i+j) frac(i+j<=40) frac(i+j<=80)")
def run(label,pairs):
    L=[];big=0;sq=0;nb=0;S=[];k=0
    for a,b in pairs:
        m,i,j=merge(a,b); k+=1
        L.append(math.log2(m)); big+= m>16; sq+= m*m>a; nb+= 100*m>a; S.append(i+j)
    print(f"{label:22s} {k} {st.median(L):6.2f} {big/k:.4f} {sq/k:.4f} {nb/k:.4f} {st.median(S)} {sum(s<=40 for s in S)/k:.4f} {sum(s<=80 for s in S)/k:.4f}")
for c in offs:
    run(f"h even 9B{c:+d}", ((82+288*h, 9*(82+288*h)+c) for h in range(base,base+N,2)))
run("h odd  9B-1", ((82+288*h, 9*(82+288*h)-1) for h in range(base+1,base+N,2)))
for mult in (3,27,81):
    run(f"h even {mult}B-1", ((82+288*h, mult*(82+288*h)-1) for h in range(base,base+N,2)))
# other residues with 9n-1
for r,M in ((1,9),(10,18),(82,288),(226,288),(154,288)):
    run(f"n={r}+{M}h(all) 9n-1", ((r+M*h, 9*(r+M*h)-1) for h in range(base+1,base+N//2+1)))
