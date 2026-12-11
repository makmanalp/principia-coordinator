# S below K: count, Residual4 membership, both arms reach 1.  Dingus4
import sys
sys.path.insert(0,"<repo>/work/think-2d94ea18b658")
from t4 import T,test4,inS,K
n=r4=0; mx=0
for B in range(10,K,144):
    if inS(B):
        n+=1; r4+= (not test4(B)[0])
        for x in (B,9*B-1):
            while x!=1: mx=max(mx,x); x=T(x)
print('S below K:',n,'in Residual4:',r4,'max orbit value',mx)
