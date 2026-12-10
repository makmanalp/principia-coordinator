import sys
sys.path.insert(0,'<repo>/work/think-28e8fa9c0dd9')
from members import *
E=29; m=MU[E]; V=1209527
allok=all(condB(x0,E,16*v,K,m) for v in range(1,V+1))
print('E=29: condB holds for every v in 1..%d: %s'%(V,allok),flush=True)
n=0;first=[]
for v in range(1,V+1):
    B=B0+144*3**25*v
    if live0(B):
        n+=1
        if v<60000: first.append(v)
print('E=29: request-0-live members with v<=%d: %d ; of these v<60000: %d ; max B bits %d'%(V,n,len(first),(B0+144*3**25*V).bit_length()),flush=True)
