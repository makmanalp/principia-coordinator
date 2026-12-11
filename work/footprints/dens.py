import sys; sys.path.insert(0,'<repo>/work/footprints')
from lib import *
print('CHEAP',len(CHEAP),'SPL',len(SPL),'INTR',len(INTR))
random.seed(1); N=60000
f=fe=0
for _ in range(N):
    h=2*random.getrandbits(160)
    if Foot(parent(h)):
        f+=1; fe+= not Excl(h)
print('even h: Foot',f/N,'Foot & not excl (F1)',fe/N)
k=ke=ft=0
for _ in range(N):
    h=8*random.getrandbits(160)+7
    b=parent(h)
    if Keep(b):
        k+=1; ke+= not Excl(h); ft+=Foot(b)
print('h=7 mod 8: Keep',k/N,'F2',ke/N,'Foot part',ft/N)
for nm,I in (('Foot',FOOT),('Own',OWN),('XC',XC),('INT',INT)):
    sl=sorted(I); import math
    print(nm,'min slope',sl[0],'max',sl[-1],'max v2',max((s&-s).bit_length()-1 for s in sl),'max 3-part',max(s//(s&-s) for s in sl))
