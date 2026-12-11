import sys,random
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
rays=load('<repo>/work/lean-bcc10c297df7/TMS.lean')
L=196609*10897
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def h(x):
  k=0
  while x!=1: x=T(x);k+=1
  return k
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
pos=[r for r in rays if r[3]>0 and r[2]<L]
w=[(L-r[2])//r[3]+1 for r in pos]; tot=sum(w)
random.seed(1); surv=0; hist={}; n=0
for _ in range(200000):
    n0,s,p0,P=random.choices(pos,weights=w)[0]
    t=random.randrange((L-p0)//P+1); n+=1
    if drops(n0+s*t): continue
    surv+=1; B=p0+P*t; d=h(9*B-1)-h(B); hist[d]=hist.get(d,0)+1
print('pairs',tot,'survive frac',surv/n,'est gates',tot*surv/n)
print(sorted(hist.items()))
