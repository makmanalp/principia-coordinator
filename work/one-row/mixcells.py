import sys
from diag import kstar, val
from classify import gates
f=sys.argv[1]; L=open(f).read().split('\n'); tgt=L[0].split()[2]; k,kp=kstar(tgt); print(f.split('/')[-1],'k*=',k)
n=0
for l in L[2:]:
    if not l.strip(): continue
    k0,M,wu,wv=l.split(); k0=int(k0); M=int(M)
    if (k0-kp)%(1<<val(M,2))==0:
        n+=1
        if n<=6 or val(M,2)>=20: print(' 2^%d 3^%d'%(val(M,2),val(M,3)),'k0',k0,len(wu),len(wv),sorted(gates(tgt,k0,M,wu,wv)))
print(' cells containing k*:',n)
