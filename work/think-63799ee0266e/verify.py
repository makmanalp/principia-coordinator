# (a) mechanism test of the rational-center transfer with a toy cutoff; (b) bank phases d0(k); (c) sizes for large v.  Bonehead6
from fractions import Fraction as Fr
import random, math
D=517727; N=66440779; E=8*D; Bl=Fr(N,E)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def Tq(p): return p//2 if p%2==0 else (3*p+D)//2     # same map on x=p/D
def targets(c):
    lev=[c]
    for _ in range(3):
        nx=[]
        for x in lev:
            nx.append(2*x)
            if x.numerator*pow(x.denominator,-1,3)%3==2: nx.append((2*x-1)/3)
        lev=nx
    return set(int(x*D) for x in lev)
random.seed(7)
for arm in ('lower','upper'):
    cen = Bl if arm=='lower' else 9*Bl-1
    tg=targets(cen); q=12 if arm=='lower' else 14; mod=3**q
    r=cen.numerator*pow(cen.denominator,-1,mod)%mod
    tested=0; neg=0
    for _ in range(40):
        Z=r+mod*random.randrange(1,10**6)          # Z = B (lower) or 9B-1 (upper), Z == center mod 3^q
        # all ancestors within 26 inverse steps and <= 12 odd steps
        st=[(Z,0,0,0)]  # value, n, o, qW   with Z=(3^o y+qW)/2^n
        while st:
            y,n,o,qw=st.pop()
            if n>=4:    # every ancestor (no cutoff)
                assert 2**n*Z==3**o*y+qw; x=Fr(2**n*cen-qw,3**o); assert (x*D).denominator==1
                assert x*Z<=cen*y
                p=int(x*D); neg+=p<0
                for _ in range(n-3): p=Tq(p)
                assert p in tg, (arm,Z,n,o)
                tested+=1
            if n<22:
                st.append((2*y,n+1,o,2*qw))
                if y%3==2 and o<12: st.append(((2*y-1)//3,n+1,o+1,2*qw+3**o))
    print(arm,'transfer verified on',tested,'(y,word) pairs;',neg,'with negative x')
# (b) phases: d0(k)=least d>=0 with 3^k | 2^d N + E   (2^d B + 1 == (2^d N+E)/E mod 3^q)
d=None; out=[]
for k in range(1,121):
    m=3**k
    if k==1: d=[x for x in range(2) if (pow(2,x,m)*N+E)%m==0][0]
    else:
        per=2*3**(k-2)
        d=[d+i*per for i in range(3) if (pow(2,d+i*per,m)*N+E)%m==0][0]
    out.append(d)
print('d0(k) k=1..12',out[:12]); print('d0(31)=',out[30],'d0(40)=',out[39]); print('jump levels <=120:',[k+1 for k in range(1,120) if out[k]>out[k-1]])
# (c) sizes
l3=math.log2(3)
for v in (1,272,300,400):
    u=0
    lg=lambda u:(4*l3-15)+u*(14*l3-22)+v*(8*l3-19)
    while lg(u)<6: u+=1
    O=4+14*u+8*v; hmin=256*math.ceil((O+22)*l3+1); L=hmin+hmin//256+12
    print('v',v,'u',u,'O',O,'q=8v+8',8*v+8,'hmin~',hmin,'L~',L,'clock',64*(int(math.log2(L))+8),'clock<=q',64*(int(math.log2(L))+8)<=8*v+8)
