#!/usr/bin/env python3
"""Large-size sampling of live row-0 sources n=4B-1 (n=39 mod 576, T^j n>=n for j<=bits n),
uniform over stay-up parity words of length L (n = the residue < 2^L), exact integers after that.
Direct gate relay (i<=2): some j<=bits(n) with x=T^j(n) = 9c-1, c=10 mod 144, c<B, and 4c-1 live.
Then P(9B-1)<->P(c) by the earlier gate Q(c).  Also: does c pay (T^k c <= B/K) and does B pay,
within clock bits(B)+1; and the in-horizon sufficient condition for liveness of 4c-1.
usage: sample.py L samples seed"""
import sys, random
K=196609
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def table(L):
    mo=[0]*(L+1)
    o=0
    for j in range(L+1):
        while 3**o <= 2**j and j>0: o+=1
        mo[j]=o if j>0 else 0
    N=[[0]*(L+2) for _ in range(L+1)]
    for o in range(L+1):
        N[L][o]=1 if o>=mo[L] else 0
    for j in range(L-1,-1,-1):
        for o in range(j+1):
            if o>=mo[j]: N[j][o]=N[j+1][o]+N[j+1][o+1]
    return mo,N
PRE=[1,1,1,0,1,1]
def draw(L,N,rng):
    w=list(PRE); o=sum(w); j=len(w)
    while j<L:
        a=N[j+1][o+1]; b=N[j+1][o]
        if rng.randrange(a+b)<a: w.append(1); o+=1
        else: w.append(0)
        j+=1
    return w
def lift(w):
    n=0; x=0; p=1; pw=1   # T^j(n + pw*t) = x + p*t
    for b in w:
        if (x&1)!=b: n+=pw; x+=p
        if b: x=(3*x+1)>>1; p*=3
        else: x>>=1
        pw<<=1
    return n
def live(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
def pay(x,cap,fuel):
    for k in range(fuel+1):
        if x<=cap: return k
        x=T(x)
    return None
def main(L,S,seed):
    rng=random.Random(seed); mo,N=table(L)
    tot=0; rel=0; relc=0; suff=0; cp=0; bp=0; both=0; full=0; js=[]
    tries=0
    while tot<S:
        tries+=1
        n=lift(draw(L,N,rng))
        if n%9!=3 or n%64!=39: continue
        if not live(n): continue
        tot+=1
        B=(n+1)//4; Lb=n.bit_length(); cap=B//K
        lowpay=pay(B,cap,B.bit_length()+1) is not None
        bp+=lowpay
        orb=[n]; x=n
        for _ in range(Lb): x=T(x); orb.append(x)
        got=False; gotfull=False; gotsuff=False; gotc=False; anyres=False
        for j in range(3,Lb+1):
            x=orb[j]
            if x%1296==89 and x<9*B-1:
                anyres=True
                c=(x+1)//9
                if live(4*c-1):
                    if not got: js.append(j)
                    got=True
                    if orb[Lb] >= ((4*c-1)<<j): gotsuff=True
                    if pay(c,cap,B.bit_length()+1) is not None:
                        gotc=True
                        if lowpay: gotfull=True
        rel+=anyres; relc+=got; suff+=gotsuff; cp+=gotc; full+=gotfull
    js.sort()
    print(f"L={L} live samples={tot} (tries {tries}) | orbit hits 9c-1,c<B: {rel} | and c in S: {relc} ({relc/tot:.4f}) | in-horizon sufficient: {suff} | and c pays in horizon: {cp} | lower arm pays in horizon: {bp} | full step: {full} ({full/tot:.4f})")
    if js: print("  relay clock j quantiles:",js[0],js[len(js)//4],js[len(js)//2],js[3*len(js)//4],js[-1])
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
