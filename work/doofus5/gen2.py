# Generic-point helper cells at a TRUE 200-bit h (exact integers).
# B=82+288h. Enumerate all integers c<=2^R*B, c=82 mod 288, c!=B with
#   T^(m+a) c = T^m B (first meeting, m<=K+5), T^(m'+a)(9c-1)=T^m'(9B-1) (m'<=K+5), same odd offset b.
# Then c' = c + 2^a 3^b (B'-B) is an exact affine helper on {h' = h mod 2^k, h' = h mod 3^max(0,-b-2)}, k=max(m,m',5)-5.
import sys,random,math,time
sys.path.insert(0,'<repo>/work/footprints')
from lib import *
K=int(sys.argv[1]); R=int(sys.argv[2]); NS=int(sys.argv[3]); seed=int(sys.argv[4]); par=sys.argv[5]
random.seed(seed)
def LOW(b): return hit(XC,b) or hit(INT,b)
t0=time.time()
for smp in range(NS):
    while True:
        h=random.getrandbits(200)
        h=(h|7) if par=='odd' else (h&~1)
        if (F2(h) if par=='odd' else F1(h)): break
    B=parent(h)
    L1=[]; x=B; p=0
    for i in range(K+6): L1.append((x,i,p)); p+=x&1; x=T(x)
    O2={}; x=9*B-1; p=0
    for i in range(K+6): O2[x]=(i,p); p+=x&1; x=T(x)
    lim=B<<R; nodes=0; n288=0; cells=[]
    for idx,(y,m,p) in enumerate(L1):
        prev=L1[idx-1][0] if idx else None
        st=[(y,0,0)]
        while st:
            x,n,o=st.pop()
            nodes+=1
            if n and x%288==82:
                n288+=1
                a=n-m; b=p-o
                d=9*x-1; q=0
                for j in range(K+6+a):
                    if j>=a and d in O2:
                        m2,p2=O2[d]
                        if m2==j-a and p2-q==b: cells.append((x,m,m2,a,b))
                        break
                    q+=d&1; d=T(d)
            x2=2*x
            if x2<=lim:
                if x2!=prev: st.append((x2,n+1,o))
                if x2%3==1:
                    x3=(x2-1)//3
                    if x3&1 and x3!=prev: st.append((x3,n+1,o+1))
    print('SAMPLE',smp,'h',h,'nodes',nodes,'n288',n288,'cells288',len(cells),'t %.0f'%(time.time()-t0),flush=True)
    for (x,m,m2,a,b) in cells:
        k=max(m,m2,5)-5
        hc=(x-82)//288
        key=('c5' if x%2304==2098 else '')+(' Foot' if Foot(x) else '')+(' LOW' if LOW(x) else '')+(' Keep' if Keep(x) else '')+(' special' if hc%32768==20871 else '')
        print('CELL',smp,'c',x,'k',k,'m',m,m2,'ab',a,b,'lg %.2f'%(math.log2(x)-math.log2(B)),'tier[',key,']',flush=True)
