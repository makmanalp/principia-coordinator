import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m, time, functools, random
from centre import shield3,share
print=functools.partial(print,flush=True)
random.seed(11)
red=[g for g in PURE if not any(h!=g and g[1]%h[1]==0 and g[0]%h[1]==h[0] for h in PURE)]
w=[Fr(576,s) for c,s in red]; tot=sum(w)
NS=int(sys.argv[1]); acc=0.0; accr=0.0; nz=0; fl=0; t=time.time(); hit=set()
for n in range(NS):
    (c,s),=random.choices(red,weights=[float(x) for x in w])
    b=c+s*random.getrandbits(200); hs=(b-82)//288
    c3=shield3(hs); sv=float(share(c3)) if c3 else 0.0
    acc+=sv; nz+=sv>0; fl+=sv==1.0
    if sv>0: hit.add((c,s))
    if (n+1)%100==0: print(n+1,'mean Shield share inside pure gates %.5g ; points with share>0: %d ; share=1: %d ; gates hit %d ; %.0fs'%(acc/(n+1),nz,fl,len(hit),time.time()-t))
print('pure gates',len(red),'share of H1 parents %.6g'%float(tot),'=> Shield in pure gates ~ %.4g of H1'%(acc/NS*float(tot)))
