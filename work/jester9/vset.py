import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import pickle,random,collections
from fam import *
res=pickle.load(open('cent2.pkl','rb'))
def vset(cl,e):   # cl: classes of D/9 = 32*v ; return residues v mod 3^e
    m=3**e; out=set()
    for (M,r) in cl:
        assert m%M==0
        for q in range(m//M):
            x=r+M*q; out.add((x*pow(32,-1,m))%m)
    return out
for hs,hl in ((-1916,[(1,0),(2,1)]),(388,[(2,1)]),(690,[(2,1)]),(1826,[(2,1)])):
    c3=res[hs][0]
    for (j,i) in hl:
        b=both(c3,j,i); e=max(v(M,3) for M,r in b)
        V=vset(b,e); S=vset(cls(c3),max(v(M,3) for M,r in cls(c3)))
        print('h*=%d helper (%d,%d): both-in-Shield <=> v=2^k*u mod 3^%d in a set of %d residues (share %.5g); by v3(v):'%(hs,j,i,e,len(V),len(V)/3**e),sorted(collections.Counter(min(v(x,3),e) if x else e for x in V).items()), '| Shield alone: %d residues'%len(S), 'mod 3^%d'%max(v(M,3) for M,r in cls(c3)))
        if hs==-1916 and (j,i)==(1,0):
            pickle.dump((e,sorted(V)),open('V1916.pkl','wb')); print('   V =',sorted(V)[:40],'...')
# direct verification of the -1916 family: k=5 mod 6, k>=125, u=15 mod 16, v in V
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,s):
    for _ in range(s): n=T(n)
    return n
e,V=pickle.load(open('V1916.pkl','rb')); Vs=set(V); random.seed(1); ok=0; tried=0
M1=2**20*3**8
c3=res[-1916][0]; C=cls(c3)
def inS(b):   # membership via the computed 3-adic classes at the centre (needs b = B* mod 2^67)
    x=(b+551726)//9
    return any((x-r)%M==0 for M,r in C)
while ok<1500:
    k=125+6*random.randrange(0,80); 
    if k%6!=5: k+= (5-k)%6
    u=random.getrandbits(120)|1
    u=u-(u%16)+15
    tried+=1
    if (pow(2,k,3**e)*u)%3**e not in Vs: continue
    B=82+288*(-1916+(1<<k)*u); c=(B-551726)//2
    assert c==82+288*(-1916+(1<<(k-1))*u) and 0<c<B and B%576==82 and c%576==82
    assert it(B,k+9)==it(c,k+8) and it(9*B-1,k+7)==it(9*c-1,k+6)
    assert inS(B) and inS(c)
    ok+=1
print('verified',ok,'members (accepted share of u: %.4f)'%(ok/tried))
