# Per request ray (sb,ss,pb,ps): source n=sb+ss t, parent B=pb+ps t.  Exact integers.
# For random large t: which arm (B or 9B-1) does the source orbit merge with (affinely, early), and
# does the other arm's orbit pass below n early?
import sys,random,collections
from fractions import Fraction
sys.path.insert(0,'<repo>/work/think-bd366b6c45d1')
from nat import rays,T
random.seed(7)
def orb(x,L):
    o=[x]
    for _ in range(L): x=T(x); o.append(x)
    return o
L=70
cnt=collections.Counter(); ratios=[]; bysrc=collections.defaultdict(list); ex={}
for i,(sb,ss,pb,ps) in enumerate(rays):
    res=set()
    for _ in range(3):
        t=random.getrandbits(400)
        n=sb+ss*t; B=pb+ps*t
        on=orb(n,L); oB=orb(B,L); oU=orb(9*B-1,L)
        sn={v:k for k,v in reversed(list(enumerate(on)))}
        mL=next(((sn[v],k) for k,v in enumerate(oB) if v in sn),None)
        mU=next(((sn[v],k) for k,v in enumerate(oU) if v in sn),None)
        dL=next((k for k,v in enumerate(oB) if v<n),None)
        dU=next((k for k,v in enumerate(oU) if v<n),None)
        key=('L' if mL else '')+('U' if mU else '') or 'none'
        other=('lowDrops' if dL is not None else '')+('upDrops' if dU is not None else '')
        res.add((key,other))
    key=tuple(sorted(res)); cnt[key]+=1; ex.setdefault(key,(i,rays[i]))
    ratios.append((Fraction(ps,ss),i)); bysrc[(sb%ss,ss)].append(i)
for k,v in cnt.most_common(): print(v,k,ex[k])
ratios.sort(); print('min ps/ss',float(ratios[0][0]),ratios[0][1],'max',float(ratios[-1][0]),ratios[-1][1])
print('max pb/sb',max((pb/sb,i) for i,(sb,ss,pb,ps) in enumerate(rays)), 'min',min((pb/sb,i) for i,(sb,ss,pb,ps) in enumerate(rays)))
mult=collections.Counter(len(v) for v in bysrc.values()); print('source classes',len(bysrc),'requests per source class',sorted(mult.items()))
print('source strides',collections.Counter(ss for _,ss,_,_ in rays).most_common(8))
