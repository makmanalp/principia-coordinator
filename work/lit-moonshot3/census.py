from fractions import Fraction as Fr
from collections import Counter
def T(x):  # x Fraction with odd denominator
    return x/2 if x.numerator%2==0 else (3*x+1)/2
def orbit_info(x,cap=5000):
    seen={};n=0;o=0;xs=[]
    while x not in seen and n<cap:
        seen[x]=(n,o);xs.append(x)
        if x.numerator%2: o+=1
        x=T(x);n+=1
    if x not in seen: return None
    n0,o0=seen[x]
    cyc=xs[n0:]
    return n0,o0,min(cyc,key=abs),(n-n0,o-o0),seen
def merge(B):
    a=orbit_info(B);b=orbit_info(9*B-1)
    if a is None or b is None: return 'cap',None
    # same-clock merge: exists t with T^t B = T^t(9B-1)
    sa,sb=a[4],b[4]
    x,y=B,9*B-1
    for t in range(max(a[0],b[0])+a[3][0]*b[3][0]+2):
        if x==y: return 'merge',t
        x,y=T(x),T(y)
    return 'no',(a[2],a[3],b[2],b[3])
import sys
fam={'314 h even':lambda h:82+288*h if h.denominator==1 and h%2==0 else None,
     '314 h=7 mod 8':lambda h:82+288*h if h.denominator==1 and h%8==7 else None,
     '244+576t':lambda t:244+576*t if t.denominator==1 else None}
for name,f in fam.items():
    c=Counter();ex=[];tot=0
    for m in range(1,4001):
        h=Fr(-m);B=f(h)
        if B is None: continue
        tot+=1
        r,inf=merge(Fr(B))
        if r=='no':
            c[(str(inf[0]),inf[1],str(inf[2]),inf[3])]+=1
            if len(ex)<6: ex.append((int(h),B))
        else: c[r]+=1
    print(name,'tested',tot);
    for k,v in c.most_common(12): print('   ',v,k)
    print('   first non-merging h,B:',ex)
