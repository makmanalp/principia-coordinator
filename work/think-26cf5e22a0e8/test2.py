# (1) 3-adic measure of k (v=101+1458k) admitting a pure inverse receiver, by exact rational DP.
# (2) explicit failing w at fixed L for forward budget F; (3) w=1 exponential family clocks.
import sys
from fractions import Fraction as Fr
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fixedL import T,fam,in_S,fwd,inv
sys.setrecursionlimit(100000)
def measure(K,Dmax):
    # inverse words from v=101+1458k. y = y0 + 1458k*2^g/3^b. Forced while b<6 (y mod 3 fixed by y0... valid: 1458/3^b divisible by 3 iff b<=5).
    # success (slope form, k->infinity): 2^g*1458*K*27 <= 3^b * 16*243*... use B~ (16*243k)/27=144k: K*1458*2^g/3^b <= 144  <=> K*81*2^g <= 8*3^b
    ok=lambda g,b: K*81*2**g <= 8*3**b
    minlen=[None]
    from functools import lru_cache
    @lru_cache(None)
    def E(g,b,st):  # st: 'u' uniform fresh residue, 1, 2
        if ok(g,b):
            if minlen[0] is None or g<minlen[0]: minlen[0]=g
            return Fr(1)
        if g>=Dmax: return Fr(0)
        if st=='u': return (E(g,b,1)+E(g,b,2))/3
        if st==1: return E(g+1,b,2)
        return E(g+1,b+1,'u')+E(g+1,b,1)
    @lru_cache(None)
    def Fc(ym,g,b):   # forced phase, ym = y mod 3^(7-b) determines all residues until b=6
        if g>Dmax: return Fr(0)
        if b==6: return E(g,6,'u')
        M=3**(7-b); r=ym%3
        if r==0: return Fr(0)
        t=Fc((2*ym)%M,g+1,b)
        if r==2: t+=Fc(((2*ym-1)//3)%(M//3),g+1,b+1)
        return t
    tot=Fc(101%3**7,0,0)
    return tot,minlen[0],None
for K in (196609,67240278):
    for D in (100,200,400):
        m,ml,lv=measure(K,D)
        print(f"K={K} D<={D}: 3-adic measure of k with pure inverse receiver <= {float(m):.3e}; shortest word length {ml}; b=6 leaves by g {lv}")
K=196609
# (2) explicit w at L=119 whose upper arm climbs F more steps after the pinned climb: 3^(L+2) w - 1 == -2 mod 2^(F+2)
L=119
for F in (500,2000):
    mod2=1<<(F+2)
    wa=(pow(3,-(L+2),mod2)*(mod2-1))%mod2          # 3^(L+2) w == -1 mod 2^(F+2)
    w0=next(w for w in range(1,486,2) if ((1<<L)*w-17)%243==0)
    # CRT: w == wa mod 2^(F+2), w == w0 mod 243
    w=wa+mod2*(((w0-wa)*pow(mod2,-1,243))%243)
    assert w%2==1
    k,B,v=fam(L,w)
    print(f"L={L} F={F}: w bits={w.bit_length()} inS={in_S(B)} forward clock={fwd(B,10**6)} inverse(D<=70)={inv(v,B,70)[0]}")
# (3) w=1 family B_t=(2^(37+162t)-2)/27, L=33+162t
rows=[]
for t in range(0,25):
    L=33+162*t; k,B,v=fam(L,1); f=fwd(B,10**7); rows.append((t,L,f,round(f/L,3),in_S(B)))
print("w=1: (t,L,forward clock from 9B-1,clock/L,inS)"); print(rows)
