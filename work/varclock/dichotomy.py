"""(1) Exact check of the dichotomy on the node cell: 3y+14 = 2^N w, N>=7, w odd.
      w =  (-1)^N mod 4:  T^(N+2)(y) = T^(N+2)(9y-1) = (3^(N-4) w - 1)/4
      w = -(-1)^N mod 4:  T^(N+2)(9y-1) = x := (3^(N-5) w - 1)/4  and  T^(N+2)(y) = 9x+2.
 (2) Catalogue: cylinders of the #77 cell (y = 6 mod 8) whose pair first reaches a pump state
      L- : y_k = 3 z_k + 2   (state (1,2,1))   or   L+ : z_k = 3 y_k + 2  (state (1,2,0)).
 (3) Exact mass that has reached a pump state by clock k.   Stdlib, exact integers."""
import sys, random
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from collections import defaultdict
def it(n,k):
    for _ in range(k): n=T(n)
    return n
rnd=random.Random(11); a=b=0
for N in range(7,200):
    for _ in range(80):
        while True:
            w=rnd.getrandbits(rnd.choice((6,50,280)))|1
            if (2**N*w-14)%3==0: break
        y=(2**N*w-14)//3
        if y<=0: continue
        s=1 if N%2==0 else 3
        if w%4==s:
            assert it(y,N+2)==it(9*y-1,N+2)==(3**(N-4)*w-1)//4; a+=1
        else:
            x=(3**(N-5)*w-1)//4
            assert (3**(N-5)*w-1)%4==0 and it(9*y-1,N+2)==x and it(y,N+2)==9*x+2; b+=1
            assert (x<y)==(N<=14) or w<50
print("dichotomy ok: merge half",a,"; tower-jump half",b)
# exhaustive on the cell below 2^24
a=b=c=0
for y in range(62,1<<24,216):
    v=3*y+14; N=(v&-v).bit_length()-1; w=v>>N
    if N<7: c+=1; continue
    if w%4==(1 if N%2==0 else 3):
        assert it(y,N+2)==it(9*y-1,N+2); a+=1
    else:
        x=(3**(N-5)*w-1)//4; assert it(9*y-1,N+2)==x and it(y,N+2)==9*x+2; b+=1
print("cell y=62 mod 216 below 2^24: outside node cell",c,"merge half",a,"tower-jump half",b)
# catalogue
L={(1,2,1):'L-',(1,2,0):'L+'}
st0=step(step(step(START,0),1),1)
print("first entries into a pump state (bits of y, residue of y, residue of B=(4y-2)/3 2-adically, state):")
fr=[(6,3,None)]  # (residue mod 2^k, k, _)
def run(r,k):
    y=r+(1<<k)*((1<<70)+977); st=START; hit=None
    for i in range(k):
        st=step(st,y&1); y=T(y)
        if st in L and i<k-1: hit=True
    return st,hit
cat=[]
for k in range(4,15):
    for r in range(6,1<<k,8):
        st,early=run(r,k)
        if st in L and not early:
            # exclude those merged earlier (cannot: merge absorbing)
            Bres=((4*r-2)*pow(3,-1,1<<(k+2)))%(1<<(k+2))
            cat.append((k,r,Bres,L[st]))
for k,r,Bres,nm in cat[:24]:
    print(f"  k={k:2d}  y = {r} mod 2^{k}   B = {Bres} mod 2^{k+2}   {nm}")
print("  ... total cylinders with k<=14:",len(cat),"mass (of the cell):",sum(2.0**-(k-3) for k,_,_,_ in cat))
# mass reaching a pump state by clock
cur={st0:1}; hit=0; mer=0
for j in range(1,31):
    nxt=defaultdict(int)
    for s,w in cur.items():
        for bit in (0,1):
            nxt[step(s,bit)]+=w
    mer=mer*2+nxt.pop(MERGE,0)
    h=0
    for s in list(nxt):
        if s in L: h+=nxt.pop(s)
    hit=hit*2+h; cur=nxt
    if j%4==0 or j==30: print(f"  clock {j+3:2d}: share of the #77 cell that has reached a pump state: {hit/2**j:.6f}   (merged without pump state so far: {mer/2**j:.6f})")
