# Fixed-L test for the upper arm of B=(2^(L+4)w-2)/27, 243k+17=2^L w.  Exact integers only.
import sys, statistics
K=196609
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def fam(L,w):
    t=(1<<L)*w; assert (t-17)%243==0
    k=(t-17)//243; B=10+144*k; assert 27*B+2==16*t
    return k,B,6*t-1
def in_S(B):            # oorWitness proxy: n=4B-1 does not fall below itself for n.size steps
    n=4*B-1; x=n
    for i in range(n.bit_length()+1):
        if x<n: return False
        x=T(x)
    return True
def fwd(B,cap=100000):  # least i with K*T^i(9B-1) <= B
    x=9*B-1
    for i in range(cap):
        if K*x<=B: return i
        x=T(x)
    return None
def inv(v,B,Dmax):      # least D with some Y: T^D Y = v, K*Y<=B (pure inverse receiver), DFS with exact pruning
    # node (y,g,b): y after g inverse steps, b odd-inverse. y ~ v*2^g/3^b. Success needs K*y<=B.
    best=[None]; nodes=[0]
    import math
    lg=math.log2(v*K/B)  # need b*log2(3)-g > lg (approx; exact test below)
    def rec(y,g,b):
        nodes[0]+=1
        if K*y<=B:
            if best[0] is None or g<best[0]: best[0]=g
            return
        lim=Dmax if best[0] is None else best[0]-1
        if g>=lim: return
        # optimistic: all remaining steps odd-inverse (factor 2/3 each, y'=(2y-1)/3 < 2y/3)
        if (b+(lim-g))*1.5849625-(lim) <= lg-1: return
        r=y%3
        if r==0: return
        if r==2: rec((2*y-1)//3,g+1,b+1)
        rec(2*y,g+1,b)
    sys.setrecursionlimit(10000)
    rec(v,0,0)
    return best[0],nodes[0]
if __name__=="__main__":
    M=int(sys.argv[1]); Dmax=int(sys.argv[2])
    for L in map(int,sys.argv[3:]):
        w0=next(w for w in range(1,486,2) if ((1<<L)*w-17)%243==0)
        F=[];S=0;I=[];nd=0
        for m in range(M):
            w=w0+486*m; k,B,v=fam(L,w)
            s=in_S(B); S+=s
            f=fwd(B); F.append((f,w))
            d,n=inv(v,B,Dmax); nd+=n
            if d is not None: I.append((w,d))
        fs=[f for f,_ in F]
        print(f"L={L} w0={w0} M={M} inS={S} fwd clock min/med/max={min(fs)}/{statistics.median(fs)}/{max(fs)} argmax w={max(F)[1]} argmin w={min(F)[1]} 2.82L+c ref={(0.585*L+ (K*81).bit_length())/0.2075:.0f}")
        print(f"   pure inverse receivers with D<={Dmax}: {len(I)} of {M}  {I[:8]}  nodes/w={nd/M:.0f}")
