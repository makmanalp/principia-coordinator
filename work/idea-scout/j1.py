#!/usr/bin/env python3
"""j=1 sparse-ancestor relay: T^i(4c-1) = 6B-1 with c<B, both on row 0.
(a) sampling at size L: share of live row-0 sources n=4B-1 such that 6B-1 has an ancestor y=4c-1<n
    (clock i<=D) that is a row-0 source and live; and c, B funded at B within bits(B)+1 clocks.
(b) explicit classes for a given i: words u of length i (prefix-live), y = rho mod 9*2^(i+5).
usage: j1.py sample L samples seed D | j1.py classes i"""
import sys, random, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sample import table, draw, lift, live, pay, T, K
def preds(z):
    yield 2*z
    if z%3==2: yield (2*z-1)//3
def sample(L,S,seed,D):
    rng=random.Random(seed); mo,N=table(L); tot=0; r=0; rf=0; bp=0; ih={}; viol=0
    while tot<S:
        n=lift(draw(L,N,rng))
        if n%9!=3 or n%64!=39 or n<615 or not live(n): continue
        tot+=1; B=(n+1)//4; cap=B//K; fuel=B.bit_length()+1
        low=pay(B,cap,fuel) is not None; bp+=low
        x=T(n); fr=[z for z in preds(x) if z!=n]; got=gf=False
        for i in range(2,D+1):
            nf=[]
            for z in fr:
                if z<n and z%576==39 and z>=615:
                    # prefix-liveness of z through clock i, then inheritance
                    w=z; ok=True
                    for _ in range(i):
                        w=T(w)
                        if w<z: ok=False;break
                    if ok:
                        if not live(z): viol+=1
                        if not got: ih[i]=ih.get(i,0)+1
                        got=True
                        if low and pay((z+1)//4,cap,fuel) is not None: gf=True
                if z<(n<<5): nf.extend(preds(z))
            fr=nf
        r+=got; rf+=gf
    print(f"L={L} samples {tot}: lower arm of B funded in horizon {bp} ({bp/tot:.2%}); j=1 relay (i<={D}) {r} ({r/tot:.4%}); relay and c,B funded in horizon {rf} ({rf/tot:.4%}); inheritance violations {viol}")
    print("  first relay clock i histogram:",sorted(ih.items()))
def classes(i):
    # enumerate residues y mod 2^i by parity word; keep prefix-live words with 3^(o-1) > 2^(i-1)
    out=[]
    def rec(k,y,pw,x,p,o,okp):
        if k==i:
            if 3**(o-1)>2**(i-1): out.append((y,x,o))
            return
        for b in (0,1):
            yy,xx=y,x
            if (xx&1)!=b: yy+=pw; xx+=p
            if b: nx=(3*xx+1)>>1; np_=p*3; no=o+1
            else: nx=xx>>1; np_=p; no=o
            if 3**no>2**(k+1): rec(k+1,yy,pw<<1,nx,np_,no,okp)
    rec(0,0,1,0,1,0,True)
    res=[]
    for (y0,x0,o) in out:
        # y = y0 + 2^i s, x = x0 + 3^o s ; need x = 59 mod 864, y = 39 mod 576
        M=9*2**(i+5)
        for s in range(9*32):
            y=y0+(s<<i); x=x0+3**o*s
            if x%864==59 and y%576==39: res.append((y%M,o))
    return res
if __name__!="__main__": pass
elif sys.argv[1]=="sample": sample(*[int(a) for a in sys.argv[2:6]])
else:
    i=int(sys.argv[2]); res=classes(i); M=9*2**(i+5)
    print(f"i={i}: {len(res)} classes y mod {M} (=9*2^{i+5}); density among row-0 sources {len(res)*576/M:.3e}")
    rng=random.Random(1); bad=0
    for (rho,o) in res:
        for _ in range(20):
            y=rho+M*rng.randrange(1,2**rng.randrange(10,300))
            x=y
            for k in range(i):
                x=T(x)
                if x<y: bad+=1
            B=(x+1)//6; c=(y+1)//4
            if (x+1)%6 or B%144!=10 or c%144!=10 or not c<B or T(4*B-1)!=x: bad+=1
    print("  replay failures:",bad, "| first classes (rho, odd steps):",res[:6])
