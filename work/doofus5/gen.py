# generic-point helper cells: exact integer search.
# For h (mod 2^K), B0=82+288h. Find all integers c0<=2^R*B0, c0!=B0, with
#   T^(m+a) c0 = T^m B0, T^(m'+a)(9c0-1) = T^m'(9B0-1), m,m'<=K+5, equal odd-count offsets b.
# Then c = c0 + 2^a 3^b (B-B0) is an exact affine helper on h = h0 mod 2^k, k = max(m,m',5)-5
# (plus a 3-adic ball if b < -2).  Output one line per cell.
import sys,random,math
K=int(sys.argv[1]); R=int(sys.argv[2]); NS=int(sys.argv[3]); seed=int(sys.argv[4]); par=sys.argv[5]
random.seed(seed)
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orb(x,L):
    d={}; p=0; lst=[]
    for i in range(L+1):
        if x not in d: d[x]=(i,p)
        lst.append((x,i,p))
        p+=x&1; x=T(x)
    return d,lst
for smp in range(NS):
    h=random.getrandbits(200)
    h=(h>>3<<3)|7 if par=='odd' else (h>>1<<1)
    h0=h%2**K; B0=82+288*h0
    O1,L1=orb(B0,K+5); O2,_=orb(9*B0-1,K+5)
    lim=B0<<R; seen=set(); nodes=0; found=[]
    for (y,m,p) in L1:
        st=[(y,0,0)]
        while st:
            x,n,o=st.pop()
            if x in seen: continue
            seen.add(x); nodes+=1
            if n and x!=B0:
                a=n-m; b=p-o
                d=9*x-1; q=0
                for j in range(K+6+a):
                    if j-a>=0 and d in O2:
                        m2,p2=O2[d]
                        if m2==j-a and p2-q==b: found.append((x,m,m2,a,b))
                        break
                    q+=d&1; d=T(d)
            x2=2*x
            if x2<=lim:
                st.append((x2,n+1,o))
                if x2%3==1 and (x2-1)//3 %2==1: st.append(((x2-1)//3,n+1,o+1))
    for (x,m,m2,a,b) in found:
        k=max(m,m2,5)-5
        print('CELL',smp,h0,x,'k',k,'m',m,m2,'ab',a,b,'lg %.2f'%math.log2(x/B0),'r288',x%288==82,'r2304',x%2304==2098,flush=True)
    print('SAMPLE',smp,h0,'nodes',nodes,'cells',len(found),flush=True)
