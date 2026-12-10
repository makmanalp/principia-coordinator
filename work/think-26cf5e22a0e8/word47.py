# Constant-clock inverse receiver at every L: find all 47-step parity words with b>=43 odd steps ending in 101 mod 1458,
# then for each L solve the CRT for w and verify Step's two direct labels in exact integers.
import sys,os,itertools
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fixedL import T,fam,in_S
K=196609; G=47
def lift(word):            # least z0>=0 whose first len(word) parities are word (1=odd); returns z0, T^G z0, b
    z=0; 
    for n in range(1,len(word)+1):   # fix bit n-1
        x=z
        for i in range(n-1): x=T(x)
        if x%2!=word[n-1]: z+=1<<(n-1)
    x=z
    for p in word: assert x%2==p; x=T(x)
    return z,x,sum(word)
found=[]
for ne in range(4,5):
    for ev in [(39,41,42,45)]+[c for c in itertools.combinations(range(G),ne) if '--full' in sys.argv]:
        word=[0 if i in ev else 1 for i in range(G)]
        b=G-ne
        if K*81*2**G>8*3**b: continue
        z0,v0,b=lift(word)
        if v0%729==101: found.append((ev,z0,v0,b))
print("words with slope criterion and endpoint 101 mod 729:",len(found))
for ev,z0,v0,b in found[:5]: print(" even positions",ev,"z0",z0,"v0",v0,"b",b)
ev,z0,v0,b=found[0]
bad=0; rows=[]
for L in list(range(70,400))+[1000,5000]:
    M2=1<<(L+2); M3=3**b
    a2=(1<<(L+1))-1                    # v == 2^(L+1)-1 mod 2^(L+2)  (w odd)
    v=a2+M2*(((v0-a2)*pow(M2,-1,M3))%M3)
    for rep in range(3):               # three members of the class
        vv=v+rep*M2*M3
        w=(vv+1)//(3<<(L+1)); assert (vv+1)==3*(1<<(L+1))*w and w%2==1
        k,B,v_=fam(L,w); assert v_==vv
        s=(vv-v0)//M3; Y=z0+(1<<G)*s
        x=Y
        for i in range(G): x=T(x)
        y3=9*B-1
        for i in range(3): y3=T(y3)
        lo=B
        n_=(L-4)//2
        for i in range(7+2*n_): lo=T(lo)
        assert lo==1+3**n_*2**(L-3-2*n_)*w
        good=(x==vv==y3) and Y>0 and K*Y<=B and lo>0 and K*lo<=B
        bad+= (not good)
        if rep==0: rows.append((L,w.bit_length(),in_S(B),good))
print("failures:",bad,[r[0] for r in rows if not r[3]])
print("L, bits of least w, in S (oor proxy), verified:",rows[:6],rows[40:44],rows[-3:])
print("least L with all least-w members in S from there on:",max([r[0] for r in rows if not r[2]],default=None))
