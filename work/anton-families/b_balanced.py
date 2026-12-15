#!/usr/bin/env python3
# Check of n-4bf3684971 bit bound. Shortcut map T x = x/2 (even), (3x+d)/2 (odd). Parity vector -> least positive x via lifting.
# Balanced: B_i = #odd departures before i-th even departure, |B_i - iL|<=w for i<=d. Bound: log2(x+1) >= (1-rho/2) d L.
import itertools, math, sys
rho=math.log2(3)
def least_x(vec,dd):
    """least positive x with given parity vector of T^k(x), k<len(vec), in world 3x+dd; vec bits 1=odd."""
    r=0; mod=1; o=0; c=0  # T^k(x)=(3^o x + c)/2^k  (c integer, tracked exactly)
    k=0
    for bit in vec:
        # T^k(r+mod*m) = (3^o r + c)/2^k + 3^o*m ; need integer
        val=(3**o*r+c)//2**k
        assert (3**o*r+c)%2**k==0
        par=val&1
        m=0 if par==bit else 1  # 3^o odd so parity flips with m
        r+=mod*m; mod*=2
        # advance: apply T to get T^{k+1}: x_{k+1}=(3^o x + c)/2^k ; step: if bit: (3*y+dd)/2 else y/2
        if bit: c=3*c+dd*2**k; o+=1   # (3*(3^o x+c)/2^k + dd)/2 = (3^{o+1}x + 3c + dd 2^k)/2^{k+1}
        k+=1
    return r if r>0 else mod  # r==0 only if vec all-even-compatible; take smallest positive rep
def patterns(d,L,w):
    # B_i in [iL-w,iL+w], nondecreasing, B_i>=0
    ranges=[range(max(0,i*L-w),i*L+w+1) for i in range(1,d+1)]
    for B in itertools.product(*ranges):
        if all(B[i]<=B[i+1] for i in range(d-1)): yield B
def vec_of(B):
    vec=[]; prev=0
    for b in B: vec+= [1]*(b-prev)+[0]; prev=b
    return vec
def run(dd,dcount,L,w):
    best=None;n=0
    for B in patterns(dcount,L,w):
        n+=1; x=least_x(vec_of(B),dd)
        if best is None or x<best[0]: best=(x,B)
    x,B=best
    return n,x,B,math.log2(x+1)/(dcount*L)
def brute(dd,dcount,L,w,lim):
    """verify pattern method by scanning x<lim directly"""
    for x in range(1,lim):
        y=x;B=0;i=0;ok=True
        steps=0
        while i<dcount and steps<10000:
            if y&1: y=(3*y+dd)//2; B+=1
            else:
                y//=2; i+=1
                if abs(B-i*L)>w: ok=False;break
            steps+=1
            if y<=0: ok=False;break
        if ok and i==dcount: return x
    return None
if __name__=="__main__":
    print("bound constant 1-rho/2 =",1-rho/2,"; 2-3/rho =",2-3/rho)
    dd=int(sys.argv[1]) if len(sys.argv)>1 else 1
    print(f"world 3x+{dd}")
    for w in (0,1,2):
        for dc in (2,3,4,5,6):
            for L in (2,3,4,6,8):
                if (2*w+1)**dc>200000: continue
                n,x,B,ratio=run(dd,dc,L,w)
                print(f"w={w} d={dc} L={L} patterns={n} min x={x} (bits {math.log2(x+1):.1f}) B={B} bits/(dL)={ratio:.3f} bound 0.2075 {'ok' if ratio>=1-rho/2 else 'BELOW'}")
