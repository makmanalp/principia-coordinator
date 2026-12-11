# Literal L2 hits: orbit points of the arms B, 9B-1 lying strictly above B/K that are sparse gates
#   type S : v in S, v < B          type U : v = 9c-1, c in S, c < B
# for random B = 10 + 144k of a given bit size.  Exact integers; S and test4 from the Lean-faithful t4.py.  Dingus4.
import sys,random
sys.path.insert(0,"<repo>/work/think-2d94ea18b658")
from t4 import T,test4,inS,K
bits=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(1000+bits)
def window(B,x):
    o=[]
    while K*x>B:
        o.append(x); x=T(x)
    return o          # orbit points strictly above B/K, up to first entry into [1,B/K]
def scan(B):
    res=[]; cand=0; steps=0
    for arm,x in (('lo',B),('up',9*B-1)):
        o=window(B,x); steps+=len(o)
        for i,v in enumerate(o):
            if i==0: continue
            if v<B and v%144==10:
                cand+=1
                if inS(v): res.append((arm,'S',i,v))
            if v%1296==89 and (v+1)//9<B:
                cand+=1
                if inS((v+1)//9): res.append((arm,'U',i,v))
    return res,cand,steps
st={}
rows=[]
for n in range(N):
    k=random.getrandbits(bits-8)|(1<<(bits-9)); B=10+144*k
    s=inS(B)
    if not s:
        if n%10: continue
        key='notS'
    else:
        key='S&R4' if not test4(B)[0] else 'S-R4'
    res,cand,steps=scan(B)
    d=st.setdefault(key,dict(n=0,hitB=0,hits=0,cand=0,steps=0))
    d['n']+=1; d['hitB']+=bool(res); d['hits']+=len(res); d['cand']+=cand; d['steps']+=steps
    if res: rows.append((key,B,res))
print('bits',bits,'sampled',N)
for k,d in st.items(): print(k,d,'share with a hit %.4f'%(d['hitB']/d['n']),'S-rate among candidates %.4f'%(d['hits']/max(1,d['cand'])),'mean window steps %.1f'%(d['steps']/d['n']))
for r in rows[:40]: print(r)
