import sys, time
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
lo,hi=int(sys.argv[1]),int(sys.argv[2]); tag=sys.argv[3]
BIG=2**70*3**30
t0=time.time(); f=open(f'pre_{tag}.txt','w'); n=0
m=-hi; m+= (7-m)%8
while m<-lo:
    c=parent(m+BIG)
    if FloorS(c):
        f.write(f'{m}\n'); f.flush(); n+=1
    m+=8
    if (m//8)%50000==0:
        open(f'pre_{tag}.prog','w').write(f'{m} hits {n} t {time.time()-t0:.0f}\n')
        if time.time()-t0>900: break
open(f'pre_{tag}.prog','a').write(f'DONE at {m} hits {n} t {time.time()-t0:.0f}\n')
