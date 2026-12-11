# Asynchronous search: for S parents B (t=2^d q), over ALL S helpers B'<B, follow both arms (w' and 9B'-1) for
# 3*bits steps and record every hit on column q: x+1 = 2^a 3^b q, total grade G=a+b (x then climbs to 3^G q-1).
# Reports the largest G reached versus d (target d+2).  python3 -I async.py <TriplingMersenneSupport.lean>
import sys
sys.path.insert(0,'../audit-R3')
from decode import load
rays=load(sys.argv[1])
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def drops(n):
    x=n
    for i in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
def inS(c):
    if c%144!=10: return False
    for (n0,s,p0,P) in rays:
        if P>0 and p0<=c and (c-p0)%P==0:
            if not drops(n0+s*((c-p0)//P)): return True
    return False
def prof(B):
    i=(B-10)//144; t=17+243*i; d=(t&-t).bit_length()-1; return t,d,t>>d
NI=int(sys.argv[2]) if len(sys.argv)>2 else 60000
Sp=[B for B in range(10,10+144*NI,144) if inS(B)]
def grade(x,q):
    y=x+1
    if y%q: return None
    y//=q; G=0
    while y%2==0: y//=2; G+=1
    while y%3==0: y//=3; G+=1
    return G if y==1 else None
hist={}; best=[]
n12=[0,0]
for B in Sp:
    t,d,q=prof(B)
    if d<7 or q<5: continue
    if q%12==1:
        n12[0]+=1; n12[1]+=inS(12*q-2)
    mx=None
    for B1 in Sp:
        if B1>=B: break
        for arm,x in (("low",B1//2),("up",9*B1-1)):
            for k in range(3*x.bit_length()):
                G=grade(x,q)
                if G is not None and G>=1:
                    if mx is None or G>mx[0]: mx=(G,B1,arm,k)
                x=T(x)
    if mx:
        hist[mx[0]-d]=hist.get(mx[0]-d,0)+1; best.append((mx[0]-d,B,d,q)+mx)
    else: hist[None]=hist.get(None,0)+1
print("parents tested (d>=7,q>=5):",sum(hist.values()))
print("histogram of (max grade reached on column q) - d :",sorted(hist.items(),key=lambda z:(z[0] is None,z[0])))
best.sort(reverse=True)
for b in best[:6]: print("G-d=%d B=%d d=%d q=%d G=%d helper=%d arm=%s clock=%d"%b)
print("q=1 mod 12 parents:",n12[0],"with helper 12q-2 in S:",n12[1])
