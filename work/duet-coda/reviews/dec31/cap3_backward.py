import numpy as np
for n in (13,14,15):
    M=3**n; inv=pow(2,-1,M)
    S=np.array([0],dtype=np.int64)
    for _ in range(n):
        parts=[((3*S+1)%M*pow(inv,a,M))%M for a in (1,2,3)]
        S=np.unique(np.concatenate(parts))
    print(n,len(S), f'{100*len(S)/(2*3**(n-1)):.3f}% of units')
import math; print('2log2(3)-3 =',2*math.log2(3)-3)
