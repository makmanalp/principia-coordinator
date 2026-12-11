import sys; sys.path.insert(0,'.')
from e1 import T, free_join
import random
rnd=random.Random(3); st=[]; firstdrop=[]
for _ in range(300000):
    B=10+144*rnd.getrandbits(48); i=free_join(B)
    if not i: continue
    n=4*B-1; x=n
    for _ in range(i+2): x=T(x)
    # stopping time of n
    y=n; s=0
    while y>=n: y=T(y); s+=1
    st.append((x/n, s, i+2))
print("joins:",len(st),"max z/n:",max(a for a,_,_ in st),"max z/B:",4*max(a for a,_,_ in st))
print("joins with stopping time of n > join clock:",sum(1 for a,s,k in st if s>k))
print("min (join clock - stopping time of n):",min(k-s for a,s,k in st))
