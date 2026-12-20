# density DP: parity vectors of length k after the 63 forced steps; stopped when 2^(40+j) > 3^(42+o)
from fractions import Fraction
import math
K=2000
cur={0:1}  # o -> count of unstopped vectors
out={}
for j in range(1,K+1):
    nxt={}
    for o,c in cur.items():
        for oo in (o,o+1):
            if 2**(40+j) > 3**(42+oo): continue   # stopped (descent certified for large q)
            nxt[oo]=nxt.get(oo,0)+c
    cur=nxt
    if j in (64,100,128,200,300,500,1000,2000):
        s=sum(cur.values()); out[j]=s
        print(j, "unstopped fraction S_k = 2^%.3f"%(math.log2(s)-j if s else float('-inf')))
