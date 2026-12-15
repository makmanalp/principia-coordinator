import sys
def decode(beta,j,i):
    w=['0']*j
    for l in range(i):
        p=(beta & -beta).bit_length()-1
        w[p]='1'; beta-=3**(i-1-l)*2**p
    return ''.join(w)
LM=int(sys.argv[1]); ZM=int(sys.argv[2])
B=[{0}]; first={}
for L in range(1,LM+1):
    nb=[set() for _ in range(L+1)]
    for i,S in enumerate(B):
        nb[i]|=S; nb[i+1]|={3*b+2**(L-1) for b in S}
    B=nb
    for z in range(1,ZM+1):
        if z in first: continue
        for i in range(1,L+1):
            d=3**i*z
            hit=None
            for b in B[i]:
                if b+d in B[i]: hit=(b,b+d); break
            if hit:
                first[z]=(L,i,decode(hit[0],L,i),decode(hit[1],L,i)); break
for z in range(1,ZM+1):
    if z<=48 or z not in first: print(z,first.get(z))
import math
print("max l:",max(v[0] for v in first.values()),"missing:",[z for z in range(1,ZM+1) if z not in first][:20])
print([(z,first[z][0]) for z in (2**k-1 for k in range(1,12)) if z in first])
