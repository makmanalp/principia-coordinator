import sys; sys.path.insert(0,'<repo>/work/think-c009188ccb55')
import random
from chain import child, run
random.seed(7); N=20000; D=[43,67,150,300,600]; c={x:0 for x in D}
for _ in range(N):
    d,z=3,13
    for n in range(1,D[-1]+1):
        d,z=child(d,z,random.getrandbits(1))
        if (d,z)==(0,0):
            for x in D:
                if n<=x: c[x]+=1
            break
print('Haar MC from (3,13), N=%d:'%N,{x:round(c[x]/N,4) for x in D})
# witness check
def T(x): return x//2 if x%2==0 else (3*x+1)//2
B=136522; x,y=B,9*B-1; n=0; eq=False
while not (x in (1,2) and y in (1,2)):
    x,y=T(x),T(y); n+=1; eq|=(x==y)
print('witness',B,'k',(B-10)//144,'4+27k',4+27*((B-10)//144),'clock',n,'arms',x,y,'ever equal',eq)
