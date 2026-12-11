# T1b: pumpable loops of the direct pair walk reachable from the H1 start; the rational centres they define.
import sys, random
from fractions import Fraction as F
sys.setrecursionlimit(10000)
def step(k,c,b):
    if c%2==0:
        return ((k,c//2) if b==0 else (k,(3*c+1-3**k)//2)), False
    if b==0: return (k+1,(3*c+1)//2), False
    if k>=1: return (k-1,(c-3**(k-1))//2), False
    return (1,(1-3*c)//2), True
def Tq(q):  # T on rationals with odd denominator
    return q/2 if q.numerator%2==0 else (3*q+1)/2
DEPTH=int(sys.argv[1]); LMAX=int(sys.argv[2])
# BFS: first path (bit word) to each state, depth<=DEPTH
start=(2,-28); first={start:(1,)}
front=[start]
for n in range(2,DEPTH+1):
    nf=[]
    for s in front:
        for b in (0,1):
            t,_=step(s[0],s[1],b)
            if t==(0,0) or t in first: continue
            first[t]=first[s]+(b,); nf.append(t)
    front=nf
print("states to depth",DEPTH,":",len(first))
def affine(word):
    # x-role and y-role values as affine functions (a,b) of u after reading word from (2,-16)
    k,c=2,-16; X=(F(1),F(0)); Y=(F(9),F(-16))
    for b in word:
        (k2,c2),sw=step(k,c,b)
        # determine actual parities: x-role parity is b; y-role parity from state
        ypar=(b*(3**k)+c)%2
        def ap(A,par): return (A[0]/2,A[1]/2) if par==0 else (A[0]*3/2,(A[1]*3+1)/2)
        X2=ap(X,b); Y2=ap(Y,ypar)
        if sw: X2,Y2=Y2,X2
        X,Y,k,c=X2,Y2,k2,c2
    return X,Y,(k,c)
centres={}
nloops=0
for s,p in first.items():
    # DFS for simple returns to s within LMAX
    stack=[(s,())]
    while stack:
        t,w=stack.pop()
        for b in (0,1):
            t2,_=step(t[0],t[1],b)
            if t2==(0,0): continue
            w2=w+(b,)
            if t2==s:
                nloops+=1
                X1,_,s1=affine(p); X2,_,s2=affine(p+w2)
                assert s1==s2==s
                if X1[0]!=X2[0]:
                    u=(X2[1]-X1[1])/(X1[0]-X2[0]); h=(u-71)/243
                    centres.setdefault(h,[]).append((s,len(p),w2))
                continue
            if len(w2)<LMAX: stack.append((t2,w2))
print("loops:",nloops,"distinct centres h*:",len(centres))
def cyc(q):
    seen={}; i=0
    while q not in seen:
        seen[q]=i; q=Tq(q); i+=1
        if i>5000: return None
    L=i-seen[q]; pts=[]; 
    for _ in range(L): pts.append(q); q=Tq(q)
    return min(pts),L
rows=[]
for h,l in centres.items():
    B=82+288*h
    if B.denominator%2==0: continue
    ca=cyc(B); cb=cyc(9*B-1)
    rows.append((h.denominator,abs(h.numerator),h,ca,cb,len(l),min(len(x[2]) for x in l),min(x[1] for x in l)))
rows.sort()
print("h*  cycle(B)=(min,len)  cycle(9B-1)  #loops  minperiod  minprefix")
for r in rows[:40]: print(r[2],r[3],r[4],r[5],r[6],r[7])
same=sum(1 for r in rows if r[3] and r[4] and r[3]==r[4])
print("centres:",len(rows),"both arms in the same cycle:",same,"integer centres:",[str(r[2]) for r in rows if r[0]==1][:30])
import pickle; pickle.dump(centres,open("centres.pkl","wb"))
