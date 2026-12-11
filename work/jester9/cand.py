import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m, pickle, time
t=time.time()
BOUND=2**33
cands={}   # integer B* (pos or neg) -> count of (gate,class) pairs 2-adically containing it
npairs=0
for bi,(n,fc,fs,ns,l) in enumerate(BOOK):
    cs=CS[bi]
    for g in booklist(ns,l):
        g0,g1=g[0],g[1]; x=v(g1,2)
        if (g0-82)%(2**min(x,6))!=0: continue      # need c = 82 mod 576 2-adically (mod 64)
        for (N,rho) in cs:
            a=v(N,2); m=1<<(x+a); c2=(g0+g1*rho)%m; npairs+=1
            if (c2-82)%64: continue
            if c2<BOUND: cands[c2]=cands.get(c2,0)+1
            if m-c2<BOUND: cands[c2-m]=cands.get(c2-m,0)+1
for (G,S) in DIRECT:
    m=1<<v(S,2); c2=G%m
    if (c2-82)%64==0:
        if c2<BOUND: cands[c2]=cands.get(c2,0)+1
        if m-c2<BOUND: cands[c2-m]=cands.get(c2-m,0)+1
print('pairs',npairs,'candidate centres |B*|<2^33:',len(cands),'%.0fs'%(time.time()-t))
# only B* = 82 mod 288 as integers give integer h*
ok=sorted([b for b in cands if (b-82)%288==0],key=abs)
print('with integer h*:',len(ok),'even h*:',sum(1 for b in ok if ((b-82)//288)%2==0),[((b-82)//288) for b in ok[:30]])
pickle.dump((cands,ok),open('cand.pkl','wb'))
