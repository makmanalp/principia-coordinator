import sys, math
from e1_tail import explore
from e2_random import random_cycle
L=int(sys.argv[1]); W=float(sys.argv[2]); seed=int(sys.argv[3])
d,cyc,q=random_cycle(L,W,seed)
mC,E1,E2,logs,low,nodes=explore(d,cyc,6)
cs=set(cyc); x=min(low); word=''; lev=[]
while x not in cs:
    word+=str(x&1); lev.append(round(math.log2(x/mC),1)); x=(3*x+d)>>1 if x&1 else x>>1
print("len",len(word),"ones",word.count('1')); print(word[:400]); print(lev[:60], lev[-10:])
print("gcd(MK,d)=",math.gcd(min(low),d), "gcd(mC,d)=",math.gcd(mC,d), "entry idx",cyc.index(x))
