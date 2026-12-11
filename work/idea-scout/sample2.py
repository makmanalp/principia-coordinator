#!/usr/bin/env python3
"""Upper-arm sharing on row 0, large sizes (exact integers; sampler from sample.py).
For a live row-0 source n=4B-1: look for a row-0 parent c<B, c>=154, c in S (4c-1 live) with
Meet(9B-1, 9c-1): some orbit point x_j (j<=bits n) of n equals T^i(4c-1).
 direct: i=2, x_j=9c-1  (x_j = 89 mod 1296)
 general: backward tree from x_j to depth D (i<=D), excluding the orbit itself.
Then Step(B) follows if c and B are funded at B (enter [1,B/K]); we test both within bits(B)+1 clocks.
Also the in-horizon sufficient condition for liveness of 4c-1 in the direct case:
 x_L >= (4c-1)*2^e, e=max(0, j-2+bits(4c-1)-bits(n)).
usage: sample2.py L samples seed D"""
import sys, random, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sample import table, draw, lift, live, pay, T, K
def preds(z):
    yield 2*z
    if z%3==2: yield (2*z-1)//3
def main(L,S,seed,D):
    rng=random.Random(seed); mo,N=table(L)
    tot=0; c_dir=0; c_dirS=0; c_suff=0; c_dirfull=0; c_gen=0; c_genfull=0; c_sufffull=0; bp=0
    jh={}
    while tot<S:
        n=lift(draw(L,N,rng))
        if n%9!=3 or n%64!=39 or n<615: continue
        if not live(n): continue
        tot+=1
        B=(n+1)//4; Lb=n.bit_length(); cap=B//K; fuel=B.bit_length()+1
        lowpay=pay(B,cap,fuel) is not None; bp+=lowpay
        orb=[n]; x=n
        for _ in range(Lb): x=T(x); orb.append(x)
        d=ds=suff=dfull=sfull=False; g=gfull=False
        for j in range(3,Lb+1):
            x=orb[j]
            if x%1296==89 and x<9*B-1:
                d=True; c=(x+1)//9
                if c>=154 and live(4*c-1):
                    if not ds: jh[j]=jh.get(j,0)+1
                    ds=True
                    e=max(0,j-2+(4*c-1).bit_length()-Lb)
                    sf = orb[Lb] >= ((4*c-1)<<e)
                    cp = pay(c,cap,fuel) is not None
                    if sf: suff=True
                    if cp and lowpay: dfull=True
                    if cp and lowpay and sf: sfull=True
            if D>0 and not gfull:
                fr=[z for z in preds(x) if z!=orb[j-1]]
                for dep in range(1,D+1):
                    nf=[]
                    for z in fr:
                        if z<n and z%576==39 and z>=615 and live(z):
                            g=True
                            cc=(z+1)//4
                            if lowpay and pay(cc,cap,fuel) is not None: gfull=True
                        if z < (n<<6): nf.extend(preds(z))
                    fr=nf
        c_dir+=d; c_dirS+=ds; c_suff+=suff; c_dirfull+=dfull; c_sufffull+=sfull
        c_gen+=(g or ds); c_genfull+=(gfull or dfull)
    f=lambda a:f"{a} ({a/tot:.4%})"
    print(f"L={L} live row-0 samples {tot}; lower arm funded in horizon {f(bp)}")
    print(f"  direct: orbit hits 9c-1, c<B: {f(c_dir)}; and c in S: {f(c_dirS)}; with in-horizon liveness condition: {f(c_suff)}")
    print(f"  direct + c,B funded in horizon: {f(c_dirfull)}; same with in-horizon liveness condition: {f(c_sufffull)}")
    if D>0: print(f"  general (i<=2 or backward depth<={D}): relay {f(c_gen)}; relay + c,B funded in horizon: {f(c_genfull)}")
    print("  first direct relay clock histogram:",sorted(jh.items())[:12])
main(*[int(a) for a in sys.argv[1:5]])
