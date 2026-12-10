# first moment of terminal exits: vertices of B's component with slope < 144/K (i.e. K*v <= B for large X), first passage
import sys,pickle,math
from fractions import Fraction as F
from collections import defaultdict
K=196609; LC=int(sys.argv[1]); JM=int(sys.argv[2]); CAPL=int(sys.argv[3])
fx=pickle.load(open('frontx%d.pkl'%LC,'rb'))
def below(e,j): return 2**e*K < 144*3**(14+j) if e>=0 else K < 144*3**(14+j)*2**(-e)
L3=math.log2(3)
layer=defaultdict(int); tot=defaultdict(F)
emin=min(fx); pending=defaultdict(list)
for x,m in fx.items(): pending[x+1].append(m)
e=emin+1; alive=True
emax=int(CAPL+L3*(14+JM))+2
while e<=emax:
    for m in pending.get(e,[]):
        if below(e,1): tot[1]+=F(m,3)
        else: layer[1]+=m
    nxt=defaultdict(int)
    for j,c in layer.items():
        # D
        if (e+1)-(14+j)*L3<=CAPL: nxt[j]+=c
        if j+1<=JM:
            if below(e+1,j+1): tot[j+1]+=F(c,3**(j+1))
            else: nxt[j+1]+=c
    layer=nxt; e+=1
acc=F(0)
for j in sorted(tot):
    acc+=tot[j]
    if j in (10,15,20,25,30,40,60,100,150,200,JM): print('terminal first passage, X-depth<=%d: cum %.6e'%(14+j,float(acc)))
print('total',float(acc), 'first j with any:',min(tot) if tot else None)
