import sys,time,hashlib
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
sys.set_int_max_str_digits(0)
K=196609
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def log2(n): return n.bit_length()-1
def clock(B): return min(log2(B)+1, 64*(log2(log2(B))+8))
def v3(n,cap=10**9):
    v=0
    while n%3==0 and v<cap: n//=3; v+=1
    return v
def word(x,d):
    """inverse word at endpoint class x: d controlled odd-inverse steps, then 5d+36 pure ones.
    returns moves (inverse order, 'E': z->2z, 'O': z->(2z-1)/3), and (A,C,o): source=(A z-C)/3^o"""
    mv=[]; cur=x
    for _ in range(d):
        for j in range(4):
            z=cur<<j
            if z%3==2 and ((2*z-1)//3)%3!=0:
                mv+=['E']*j+['O']; cur=(2*z-1)//3; break
        else: raise Exception('no unit step')
    mv+=['O']*(5*d+36)
    A,C,o=1,0,0
    for m in mv:
        if m=='E': A*=2; C*=2
        else: C=2*C+3**o; A*=2; o+=1
    return mv,A,C,o
def replay(mv,Z,B):
    """literal search moves from Z; returns y, or None if an O move is illegal"""
    x=Z
    for m in mv:
        if m=='E': x=2*x
        else:
            if x%3!=2: return None
            x=(2*x-1)//3
    # forward check
    y=x
    for _ in range(len(mv)): y=T(y)
    assert y==Z
    return x
def forwardCheck(B,x):
    for i in range(log2(B)+2):
        if 0<x and K*x<=B: return i
        x=T(x)
    return None
def bank(B,Z):
    R=log2(B+1)+1; M=3**60; hits=[]
    m=Z%M
    for d in range(R):
        if (m+1)%3==0:
            val=(m+1)%M
            if val==0: N=(Z<<d)+1; vv=v3(N)
            else: vv=v3(val)
            if vv>=25:   # y<=B/K needs (2/3)^h 2^d Z < ~B/K, so h>=30 when Z>=B; exact test below anyway
                N=(Z<<d)+1
                for h in range(min(vv,R-1)+1):
                    u=N//3**h; y=(u<<h)-1
                    if u>0 and y>0 and K*y<=B: hits.append((d,h))
        m=(2*m)%M
    return hits
def build(s):
    H=3**s; D=36*s+332
    c=(-pow(8,-1,3**s))%3**s
    assert (8*c+1)%3**s==0
    mvL,A,C,o=word(10+144*c,s+2)
    cw=C*pow(A,-1,3**o)%3**o
    assert (cw-10)%9==0
    r1=((cw-10)//9)*pow(16,-1,3**(o-2))%3**(o-2); assert o-2==6*s+46
    assert (r1-c)%3**s==0
    mvU,A,C,o2=word(89+1296*r1,6*s+50)
    cw=C*pow(A,-1,3**o2)%3**o2
    assert (cw-89)%81==0
    r=((cw-89)//81)*pow(16,-1,3**(o2-4))%3**(o2-4); assert o2-4==D
    assert (r-r1)%3**(6*s+46)==0
    N=3**(D+2)
    v=(1+9*r)*pow(2,-H,N)%N
    k=((v<<H)-1)//9; assert 9*k+1==v<<H
    return k,v,mvL,mvU
rays=load('<repo>/work/audit-R3/lean/TriplingMersenneSupport.lean')
for s in map(int,sys.argv[1:]):
    t0=time.time()
    k,v,mvL,mvU=build(s); B=10+144*k; U=9*B-1; H=3**s
    print(f'--- s={s}: bits(B)={B.bit_length()} sha256(k)[:16]={hashlib.sha256(str(k).encode()).hexdigest()[:16]} v3(B+8)={v3(B+8)} v.bits={v.bit_length()}')
    print(' Physical:', 0<v<3**(36*s+334), B+6==v<<(H+4), (B+8)%3**(s+2)==0, '4(36s+334)<=3^s:',4*(36*s+334)<=H, H<=log2(B), B+1<2**(2*H))
    J=clock(B); print(' clock J(B)=',J,' log2B+1=',log2(B)+1)
    for nm,mv,Z in(('lower',mvL,B),('upper',mvU,U)):
        y=replay(mv,Z,B)
        print(f'  {nm}: len={len(mv)} odds={mv.count("O")} legal={y is not None} y>0={y>0} K*y<=B={K*y<=B} strict={K*y<B} len<=J={len(mv)<=J} bits(y)={y.bit_length()}')
    fl=forwardCheck(B,B); print(' forwardCheck B B pays at clock:',fl)
    fu=forwardCheck(B,U); print(' forwardCheck B (9B-1) pays at clock:',fu)
    bl=bank(B,B); print(' bank B B hits:',bl, f'({time.time()-t0:.0f}s)')
    bu=bank(B,6*B-1); print(' bank B (6B-1) hits:',bu)
    print(' => extended k = false (lower arm unpaid):', fl is None and not bl)
    live=[]
    for i,(sb,ss_,pb,ps) in enumerate(rays):
        if ps>0 and pb<=B and B%144==10 and (B-pb)%ps==0:
            t=(B-pb)//ps; n=sb+ss_*t; x=n; drop=False
            for f in range(n.bit_length()+1):
                if 0<x<n: drop=True;break
                x=T(x)
            live.append((i,not drop))
    print(' rays through B (index, survives):',live,' S(B)=',any(a for _,a in live), f'({time.time()-t0:.0f}s)')
