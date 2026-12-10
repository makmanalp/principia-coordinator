# exact-integer replay: lower arm 1+f/8 -> 3^k w under Low, even heights (words from comp_any)
import random
WORDS={6:(1,"dddrdddddddrdddddddrdgohhohohhohohhhhhohhohhhohohohohhrddrdrdrdrddddrdrdddddrdddddrdrddrGhohhhhohhhohohhohohhohohhhhhhhohoddddddrdddrdrddrGddrddrddddrdgohhohohhhhohohohhhhohhhoddddddrdrdrdrddrGhohhhohhhohohhhohhoddrdrdddddrdgdrdddddrdrdrdrddrGhohhhohhhohohhohohhrddddddrdrddrGhohhhhohhhhohhohhhhhhhhr"),
8:(3,"drddddddddrdddddrdgohhohohhohhhhohhhhhhrddrdrdddddrddrdddddrddddrdgohhohohhhhhhhhohhhhhohhrddddddrddddrdgohhohohhhhhhhohhhhhhhhrddrddrdrdddrdrddrdrdrdddddddrdgohhohohhohohhhohhhhohhohhhohohhrddrdrddrGhohhhhr"),
10:(4,"drddddddddrdddddrdgohhohohhohhhhohhhhhhhhhohhhhr"),
12:(5,"drddddddddrdddddrdgohhohohhohhhhohhhhhhhhhohhhhohhr")}
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
def low(c):
    return c>0 and c%144==10 and v2((27*c+2)//16) in (0,2)
def run(x,W):
    g=0
    for i,L in enumerate(W):
        if x<=0: return ('nonpos',i)
        if L=='o':
            if x%2==0: return ('par',i)
            x=3*x+1
        elif L=='h':
            if x%2: return ('par',i)
            x//=2
        elif L=='d': x*=2
        elif L=='r':
            if x%3!=1: return ('mod3',i)
            x=(x-1)//3
            if x%2==0: return ('rpar',i)
        elif L=='g':
            if not low(x): return ('gate',i)
            x=9*x-1; g+=1
        elif L=='G':
            if (x+1)%9: return ('Gdiv',i)
            x=(x+1)//9; g+=1
            if not low(x): return ('gate',i)
    return x,g
rng=random.Random(7)
for H,(k,W) in WORDS.items():
    w0=(17*pow(2,-H,243))%243
    if w0%2==0: w0+=243
    ws=[w0,w0+486]+[w0+486*rng.getrandbits(b) for b in (5,20,64,300,1000) for _ in range(40)]
    bad=0; gates=None
    for w in ws:
        f=w<<H; assert f%243==17 and w%2==1
        r=run(1+f//8,W)
        if r[0]!=3**k*w: bad+=1; first=r
        else: gates=r[1]
    print('H',H,'len',len(W),'gates',gates,'target 3^%d w'%k,'tested',len(ws),'failures',bad, first if bad else '')
