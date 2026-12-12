# identities of the NEW leaf, and how far the source slope can be coarsened
import sys; sys.path.insert(0,'<repo>/work/m-c0a35d3e9e07')
from s3_verify import *
print('points: T^13(b)=',endpoint(SRC,13),' T^13(9b-1)=',endpoint(upper(SRC),13))
for g in NEW: print('gate',g,'entry',entry(g),'exit',exit_(g))
for d in (3,9,27,81,2,4):
    if SRC[1]%d: continue
    src=(SRC[0],SRC[1]//d)
    try:
        gs=[((f[0],f[1]//d),q,bw) for f,q,bw in NEW]
        print('slope /',d,'->',src,leaf_valid(src,13,gs) if all(f[1]%d==0 for f,_,_ in NEW) else 'n/a')
    except AssertionError: print('slope /',d,'not precise')
for j in range(1000):
    b=1234+663552*j
    assert (8192*b-524)%9==0 and (8192*b-524)//9==NEW[0][0][0]+NEW[0][0][1]*j
    assert 98304*b+724==NEW[1][0][0]+NEW[1][0][1]*j
    assert (131072*b+4732)%3==0 and (131072*b+4732)//3==NEW[2][0][0]+NEW[2][0][1]*j
print('closed forms H1=(8192b-524)/9, H2=98304b+724, H3=(131072b+4732)/3: ok')
