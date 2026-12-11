# replay of the gate under F1 for a general admissible exponent k (explicit path; R3 links replayed when few)
import json, random, sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from replay import T, reach, R3
KC={int(c):v for c,v in json.load(open("kclass.json")).items()}
def gate(t,k,n,e,full=True):
    assert t%243==17
    d=(t&-t).bit_length()-1; q=t>>d
    w=(8*t-1)//27; assert 27*w==8*t-1 and w%9==5 and w%2==1 and (2*w)%144==10
    assert (2*4**k*w)%2187==673
    x=(8*w-1)//3; assert 3*x==8*w-1
    b=x
    for _ in range(k): b=4*b+1
    assert b%1458==897 and reach(b,w,2*k+6)          # ordinary
    z=2*b+1                                          # F1 wall edge
    tgt=3**(k+2)*w+2
    assert reach(z,tgt,2*k+10)                       # ordinary
    a=3**(k-1)-2
    assert tgt==2**(d+3)*3**(k-1)*q-a
    assert d+3>=n
    g=d+k+2-(n-e)
    assert g>=30 and d+2>=30
    assert reach(tgt,3**g*q-1,d+3)                   # ordinary: shadow -a to -1, then all-odd tail
    assert reach(27*w-1,3**(d+2)*q-1,d+3)            # ordinary
    lo,hi=sorted((g,d+2))
    if full:
        for h in range(lo,hi): assert R3(h,q)
    return d,g
random.seed(2)
def mk(c,d):
    k=KC[c][0]
    w0=673*pow(2*4**k,-1,2187)%2187
    t0=(27*w0+1)*pow(8,-1,59049)%59049
    q0=t0*pow(2**d,-1,59049)%59049
    q=q0+59049*random.randrange(1,1<<30)
    if q%2==0: q+=59049
    return 2**d*q,k
done=0
small=[c for c,v in KC.items() if v[3]<=120 and abs(v[0]-(v[1]-v[2]))<=60]
print("classes with threshold<=120:",len(small))
for c in small[:12]:
    k,n,e,D=KC[c]
    for d in (D,D+7):
        t,k=mk(c,d); r=gate(t,k,n,e); done+=1
print("full replay ok:",done)
# worst class, partial (R3 chain not replayed link by link)
c=224; k,n,e,D=KC[c]; t,k=mk(c,D); print("worst class partial ok:",gate(t,k,n,e,full=False), "k",k)
# one below threshold must fail the shadow step
try:
    t,k=mk(5,KC[5][3]-25); gate(t,k,KC[5][1],KC[5][2]); print("unexpected pass")
except AssertionError: print("below-threshold instance rejected (as expected)")
