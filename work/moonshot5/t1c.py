# T1c: pumping test on real H1 callers. For loop centres (incl. arms in two different cycles):
# words p w^m e give naturals h (even) with T^n(B)=T^n(9B-1) at clock 5+|p|+m|w|+|e| for every m.
import pickle, random, sys
from fractions import Fraction as F
from collections import deque
def step(k,c,b):
    if c%2==0:
        return ((k,c//2) if b==0 else (k,(3*c+1-3**k)//2)), False
    if b==0: return (k+1,(3*c+1)//2), False
    if k>=1: return (k-1,(c-3**(k-1))//2), False
    return (1,(1-3*c)//2), True
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def rolebits(u,n):
    x,y,k,c=u,9*u-16,2,-16; out=[]
    for _ in range(n):
        b=x%2; (k,c),sw=step(k,c,b); x,y=T(x),T(y)
        if sw: x,y=y,x
        out.append(b)
    return out
def solve(word):
    r=0
    for j,b in enumerate(word):
        if rolebits(r,j+1)[j]!=b: r+=1<<j
    return r
def exitword(s,maxlen=40):
    q=deque([(s,())]); seen={s}
    while q:
        t,w=q.popleft()
        if len(w)>=maxlen: continue
        for b in (0,1):
            t2,_=step(t[0],t[1],b)
            if t2==(0,0): return w+(b,)
            if t2 not in seen: seen.add(t2); q.append((t2,w+(b,)))
    return None
def absorb(s,n=44):
    cur={s:1.0}; a=0.0
    for i in range(n):
        nx={}
        for (k,c),m in cur.items():
            for b in (0,1):
                t,_=step(k,c,b)
                if t==(0,0): a+=m/2
                else: nx[t]=nx.get(t,0)+m/2
        cur=nx
        if len(cur)>400000: break
    return a,i+1
centres=pickle.load(open("centres.pkl","rb"))
random.seed(5)
pick=[F(-38,135),F(-74,243),F(-102,361),F(-222,781),F(-206,729),F(-730,2187)]
inv243=lambda n: pow(243,-1,1<<n)
# first words: p found again by BFS
def firstpath(target,depth=14):
    start=(2,-28); q=deque([(start,(1,))]); seen={start}
    while q:
        t,w=q.popleft()
        if t==target: return w
        if len(w)>depth: continue
        for b in (0,1):
            t2,_=step(t[0],t[1],b)
            if t2!=(0,0) and t2 not in seen: seen.add(t2); q.append((t2,w+(b,)))
for h in pick:
    s,lp,w=min(centres[h],key=lambda x:(len(x[2]),x[1]))
    p=firstpath(s); e=exitword(s); a,dep=absorb(s)
    ok=bad=0; maxbits=0
    for m in list(range(0,40))+[60,100,150]:
        word=p+w*m+e; n=len(word)
        r=solve(word)
        h0=((r-71)*inv243(n))%(1<<n)
        for _ in range(3):
            hh=h0+(random.getrandbits(64)<<n)
            assert hh%2==0
            B=82+288*hh; x,y=B,9*B-1; first=None
            for t in range(n+5+1):
                if x==y: first=t; break
                x,y=T(x),T(y)
            if first==n+5 and x>2: ok+=1
            else: bad+=1
            maxbits=max(maxbits,hh.bit_length())
    print(f"h*={h} state={s} |p|={len(p)} |w|={len(w)} |e|={len(e)} absorb_prob~{a:.3f}(depth {dep}) pumped callers ok={ok} bad={bad} max h bits={maxbits}",flush=True)
