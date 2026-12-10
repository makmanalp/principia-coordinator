# Independent review of Theorem U (n-43b62bc289): own symbolic + integer replay.
from fractions import Fraction as F
import random
W="ohohohohohohohoddddrddddddrdddddddrdrdddrdrddrdrddrGhohhhhhhhohohhhhohohhohoddddrddddrdgohhohohhhhhhhohhohhhhhohhrddrdrddrdrddrdrddrdrddrGho"
assert len(W)==140, len(W)
def v2(n):
    n=abs(n); c=0
    while n%2==0: n//=2; c+=1
    return c
def AB(c):  # coef = 2^A 3^b
    A=b=0; n,d=c.numerator,c.denominator
    while n%2==0: n//=2; A+=1
    while d%2==0: d//=2; A-=1
    while n%3==0: n//=3; b+=1
    while d%3==0: d//=3; b-=1
    assert n==1 and d==1
    return A,b
# ---- symbolic: x = c*f + d
def sym():
    c,d=F(6),F(-1); rows=[]   # rows: (letter, A,b,d before, kind of test)
    for i,L in enumerate(W):
        A,b=AB(c)
        rows.append((i,L,A,b,d))
        if L=='o': c,d=3*c,3*d+1
        elif L=='h': c,d=c/2,d/2
        elif L=='d': c,d=2*c,2*d
        elif L=='r': c,d=c/3,(d-1)/3
        elif L=='g': c,d=9*c,9*d-1
        elif L=='G': c,d=c/9,(d+1)/9
    rows.append((len(W),'END',*AB(c),d))
    return rows
R=sym()
print("end:",R[-1])
# parity tests: 'o' needs x odd (A at x); 'h' needs x even (A at x); 'r' needs result odd (A same as x), x==1 mod 3
par=[r for r in R if r[1] in 'ohr']
print("min A overall",min(r[2] for r in R),"min A at parity tests",min(r[2] for r in par),"min b overall",min(r[3] for r in R))
# gate parents c: for 'g' it's the value before; for 'G' the value after
gates=[]
for k,r in enumerate(R[:-1]):
    if r[1]=='g': gates.append(('g',)+r[2:])
    if r[1]=='G': gates.append(('G',)+R[k+1][2:])
print("gates (kind,A,b,d):",gates)
# b needed: r at x needs x mod 3 -> b>=-4 ; result; gate c mod 9 -> b_c>=-3; all values integral -> b>=-5
print("min b at r-source",min(r[3] for r in R if r[1]=='r'),"min b at gate c",min(g[2] for g in gates))
# positivity threshold: x>0 iff f > -d/c
thr=max(-r[4]/(F(2)**r[2]*F(3)**r[3]) for r in R); print("positivity threshold f >",thr, "; gate c thresholds",[ -g[3]/(F(2)**g[1]*F(3)**g[2]) for g in gates])
# 2-adic check of d: parity of d at tests as 2-adic integer (d in Z[1/3]); need d's 2-adic val >=0
def par2(d):  # parity of d in Z_2
    assert d.denominator%2==1
    return (d.numerator*pow(d.denominator,-1,2))%2
bad=[r for r in R if r[4].denominator%2==0]; print("d with even denominators:",len(bad))
# ---- integer replay
def replay(f,verbose=False):
    assert f%243==17
    k=(f-17)//243; B=10+144*k
    x=6*f-1
    def low(c):
        if c<=0 or c%144!=10: return False
        fc=(27*c+2)//16
        return v2(fc) in (0,2)
    for i,L in enumerate(W):
        if x<=0: return (i,L,'nonpos')
        if L=='o':
            if x%2==0: return (i,L,'par')
            x=3*x+1
        elif L=='h':
            if x%2: return (i,L,'par')
            x//=2
        elif L=='d': x*=2
        elif L=='r':
            if x%3!=1: return (i,L,'mod3')
            x=(x-1)//3
            if x%2==0: return (i,L,'rpar')
        elif L=='g':
            if not low(x): return (i,L,'gate')
            x=9*x-1
        elif L=='G':
            if (x+1)%9: return (i,L,'Gdiv')
            x=(x+1)//9
            if not low(x): return (i,L,'gate')
    if x!=128*f: return ('end',x)
    # corollary identities
    def T(n): return n//2 if n%2==0 else (3*n+1)//2
    y=9*B-1
    for _ in range(3): y=T(y)
    if y!=6*f-1: return ('T3',)
    if f%8==0:
        y=B
        for _ in range(7): y=T(y)
        if y!=1+f//8: return ('T7',)
    return None
def parent(H,rng,bits):
    # f=2^H w, w odd, f==17 mod 243
    while True:
        w=rng.getrandbits(bits)|1
        # adjust w mod 486 so that 2^H w == 17 mod 243
        t=(17*pow(2,-H,243))%243
        w=w-(w%243)+t
        if w%2==0: w+=243
        if w>0 and (w<<H)%243==17 and w%2==1: return w<<H
def least(H):
    t=(17*pow(2,-H,243))%243
    if t%2==0: t+=243
    return t<<H
rng=random.Random(20261209)
fails={}; n=0
Hs=list(range(1,31))+[31,32,33,47,48,63,64,65,100,127,128,129,255,256,500,1000,4096]
for H in Hs:
    tests=[least(H),least(H)+ (486<<H)]+[parent(H,rng,b) for b in (3,9,17,40,64,200,1000) for _ in range(6)]
    res=[replay(f) for f in tests]
    n+=len(tests)
    bad=[r for r in res if r]
    if bad: fails[H]=(len(bad),len(tests),bad[0])
print("tested",n,"parents; failing heights:")
for H,v in fails.items(): print(" H",H,v)
print("passing heights:",[H for H in Hs if H not in fails])
