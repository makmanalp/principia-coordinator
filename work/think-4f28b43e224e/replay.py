# Exact replay: every link is an ordinary shortcut segment (a -> T^j(a) = c, checked) or one F1 wall edge
# b ~ 2b+1 with b = 897 mod 1458, b>0.
import random, sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def reach(a,c,L):
    for j in range(L+1):
        if a==c: return True
        a=T(a)
    return False
def meet(a,c,L):
    A=set(); x=a
    for j in range(L+1): A.add(x); x=T(x)
    x=c
    for j in range(L+1):
        if x in A: return True
        x=T(x)
    return False
WP={4:(-186169216,67,25,56,17), -3:(-392081827,57,18,65,22)}
def wall_edge(x):
    # x = 1346 mod 2187 positive: returns (x, 3x+2) after checking b=(2x-1)/3 is an F1 point and both ordinary links
    assert x>0 and x%2187==1346
    b=(2*x-1)//3; assert 3*b==2*x-1 and b%1458==897 and b>0
    assert T(b)==x and T(T(2*b+1))==3*x+2
    return 3*x+2
def tower_jump(g,M,delta):
    """F1 => P(3^g M -1) <-> P(3^(g+delta) M -1); returns True if the explicit path checks"""
    u,n,e,n2,e2=WP[delta]
    assert (e2+1-n2)-(e-n)==delta
    m=g-e-7+n; assert m>=max(n,n2)
    N=2**m*3**7*M; x=N+u
    assert reach(x,3**g*M-1,m)            # ordinary, m steps
    y=wall_edge(x)                        # one wall edge
    assert reach(y,3**(g+delta)*M-1,m)    # ordinary
    return True
def R3(g,M):
    # g ~ g+1 for g>=30 via chains of +4 (needs g>=32) and -3 (needs g>=33)
    assert g>=30
    if g>=32: return tower_jump(g,M,4) and tower_jump(g+4,M,-3)
    if g==31: seq=[(34,-3),(37,-3),(33,4),(36,-3),(36,-3)]  # 31~34~37~33~36... 
    # explicit: 31~34 (jump from 34 by -3), 34~37, 37~33 (jump from 33 by +4), 33~36, 36~32? no: handle below
    if g==31:
        return tower_jump(34,M,-3) and tower_jump(37,M,-3) and tower_jump(33,M,4) and tower_jump(36,M,-3) and tower_jump(32,M,4) and tower_jump(35,M,-3)
        # 31~34~37~33~36 ; 32~36 ; (35~32 extra, unused)
    if g==30:
        return tower_jump(33,M,-3) and tower_jump(33,M,4) and tower_jump(37,M,-3) and tower_jump(34,M,-3)
        # 30~33~37~34~31
if __name__=="__main__":
    random.seed(1)
    c=0
    for g in list(range(30,60))+[100,500,2000]:
        for M in [1,2,3,5,6]+[random.getrandbits(random.choice([10,60,300]))+1 for _ in range(6)]:
            assert R3(g,M); c+=1
    print("R3 replay ok:",c,"instances (g,M)")
    # gate, k=2 branch: t = 51047 mod 59049, t = 2^d q, d>=28
    def gate(t):
        assert t%59049==51047 and t%243==17
        d=(t&-t).bit_length()-1; q=t>>d; assert d>=28
        w=(8*t-1)//27; assert 27*w==8*t-1 and w%9==5 and w%2==1
        B=2*w; assert B%144==10
        assert (2*4**2*w)%2187==673
        u=2*w; x=(4*u-1)//3; assert 3*x==4*u-1
        b=4*(4*x+1)+1; assert b%1458==897
        assert meet(w,b,10)                     # ordinary (sibling identities)
        z=2*b+1                                 # wall edge
        assert reach(z,81*w+2,12) and 81*w+2==24*t-1
        assert reach(24*t-1,3**(d+4)*q-1,d+3)
        assert R3(d+2,q) and R3(d+3,q)
        assert reach(27*w-1,3**(d+2)*q-1,d+3)
        return d
    n=0
    for d in [28,29,30,35,64,200]:
        for _ in range(3):
            # q odd with 2^d q = 51047 mod 59049
            q0=51047*pow(2**d,-1,59049)%59049
            q=q0+59049*random.randrange(1,1<<40)
            if q%2==0: q+=59049
            assert gate(2**d*q)==d; n+=1
    print("gate k=2 replay ok:",n)
    if len(sys.argv)>1:
        for s in (0,1):
            d=37455+39366*s
            assert pow(2,d,59049)==51047
            assert gate(2**d)==d
            print("Mersenne control ok: d =",d,"E =",d+2)
