# One-gate forward paths lying entirely above B/K, on S∩Residual4 samples (same seeds as hits.py).  Dingus4.
#  hit: orbit point v of one arm, v > B/K, with v in S (v<B) or v = 9c-1, c in S, c<B; partner p = 9v-1 or c.
#  'complete': the window of p (its orbit while > B/K) meets the window of the OTHER arm -> path B - gate - 9B-1 above B/K.
#  'direct'  : the two arm windows meet (merge value > B/K).   'pre': hit point is not on the other arm's window.
import sys,random
sys.path.insert(0,"<repo>/work/think-2d94ea18b658")
from t4 import T,test4,inS,K
bits=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(1000+bits)
def window(B,x):
    o=[]
    while K*x>B:
        o.append(x); x=T(x)
    return o
st=dict(n=0,direct=0,hit=0,pre=0,complete=0,complete_nodirect=0,S=0); ex=[]
for n in range(N):
    k=random.getrandbits(bits-8)|(1<<(bits-9)); B=10+144*k
    if not inS(B): continue
    st['S']+=1
    if test4(B)[0]: continue
    st['n']+=1
    w={'lo':window(B,B),'up':window(B,9*B-1)}; s={a:set(w[a]) for a in w}
    direct=bool(s['lo']&s['up']); st['direct']+=direct
    hit=pre=comp=False
    for arm,oth in (('lo','up'),('up','lo')):
        for i,v in enumerate(w[arm]):
            if i==0: continue
            p=None
            if v<B and v%144==10 and inS(v): p=9*v-1
            elif v%1296==89 and (v+1)//9<B and inS((v+1)//9): p=(v+1)//9
            if p is None: continue
            hit=True
            if v in s[oth]: continue
            pre=True
            if set(window(B,p))&s[oth]:
                comp=True; ex.append((B,arm,i,v,p,direct))
    st['hit']+=hit; st['pre']+=pre; st['complete']+=comp; st['complete_nodirect']+=(comp and not direct)
print('bits',bits,'sampled',N,st)
for e in ex[:12]: print(e)
