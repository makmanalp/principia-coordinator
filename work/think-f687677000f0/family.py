# Exact check of the one-site family on row 224 height 6:  B = 2836+4608t, n = T^4(B) = 532+864t.
import sys, random
sys.path.insert(0,"<repo>/work/think-f687677000f0")
from g7 import cheap7, T, v2
def it(x,k):
    for _ in range(k): x=T(x)
    return x
random.seed(1); bad=0; cnt={}; tot=0; closed=0
ts=list(range(200000))+[random.getrandbits(b) for b in (40,80,200) for _ in range(3000)]
for t in ts:
    B=2836+4608*t; n=532+864*t
    assert cheap7(B)==('224',6) and it(B,4)==n and 16*n==3*B+4 and n%9==1 and n%288==244
    w=2693+4374*t
    assert it(9*B-1,8)==w-1 and it(9*n-1,4)==w
    s=449+729*t; v=v2(s); sp=s>>v; m=v+1
    assert w+1==6*s
    merge = (sp%4==(1 if v%2==0 else 3))
    # claim: merge  <=>  T^(m+2)(w-1)==T^(m+2)(w)
    assert merge == (it(w-1,m+2)==it(w,m+2))
    hn=3+v2(16+27*t)
    if t<200000:
        tot+=1
        if merge:
            assert it(9*B-1,m+10)==it(9*n-1,m+6)
            if hn<8:
                closed+=1; cnt[hn]=cnt.get(hn,0)+1
                assert cheap7(n)==('224',hn) and (hn!=6 or 2*n<=B)
            else: assert t%32==16
print("ok; t<200000: merge & n Cheap7:",closed,"/",tot,"=",closed/tot,"by height of n",sorted(cnt.items()))
