#!/usr/bin/env python3 -I
"""sqrt(n)*E_n(T) and L_n(T) at a FIXED absolute cutoff T=2^k (sites y<2^k), exact while 2^k <= Y_{n+1}(N=2^25). usage: fixedT.py k"""
import sys, math, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from table import load, Ys, cum
k=int(sys.argv[1]); lg=25
W=[('3x+1',1,'all'),('3x-1',-1,'all'),('3x+5 term',5,'term'),('3x+5 alive',5,'alive'),('3x+7 term',7,'term'),('3x+13 term',13,'term')]
data={q:load(f'out/q{q}_{lg}.txt')[0] for q in (1,-1,5,7,13)}
print(f'fixed T=2^{k}; entries sqrt(n)E_n(T) / L_n(T)   (blank = not exact: 2^k > Y_(n+1))')
print('n   '+'  '.join(f'{w[0]:>20s}' for w in W))
for n in range(2,29,2):
    row=[]
    for name,q,part in W:
        Y=Ys(q,lg,40)
        if 2**k>Y[n+1]: row.append(' '*20); continue
        D=data[q]; E,V=cum(D,n,k,part); V1=cum(D,n+1,k,part)[1]
        row.append(f'{math.sqrt(n)*E:9.5f} / {(V-V1)/E:+7.3f}')
    print(f'{n:3d} '+'  '.join(f'{r:>20s}' for r in row))
