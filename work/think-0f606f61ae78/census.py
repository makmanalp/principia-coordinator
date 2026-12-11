# Complete census for small inputs: all t=23 mod 27, t<TMAX, with B in S: every y in the backward tree of N (values <= CAPF*9B on the way)
# that is an admitted paid arm (y=C or 9C-1, C in S, C<B), with o>=h+6.  python3 -I census.py <TMAX> <CAPF>
import sys
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *
sys.setrecursionlimit(100000)
TMAX=int(sys.argv[1]); CAPF=int(sys.argv[2])
def inS(c): return any(r[1] is None for r in live_rows(c))
nB=0; nEnt=0; tot=0; first=[]; byh={}
for t in range(23,TMAX,27):
    B=(8192*t-34)//3
    if not inS(B): continue
    nB+=1
    h=(t&-t).bit_length()-1; w=t>>h; N=3**(h+5)*w-1; cap=CAPF*9*B
    found=[]
    stack=[(N,0,0)]
    while stack:
        x,m,o=stack.pop()
        if x<9*B and o>=h+6:
            if x%144==10 and x<B and inS(x): found.append(('low',x,x,m,o))
            elif x%1296==89 and inS((x+1)//9): found.append(('up',(x+1)//9,x,m,o))
        if 2*x<=cap: stack.append((2*x,m+1,o))
        if x%3==2: stack.append(((2*x-1)//3,m+1,o+1))
    a=byh.setdefault(h,[0,0]); a[0]+=1; a[1]+=bool(found)
    if found:
        nEnt+=1; tot+=len(found)
        if len(first)<8: first.append((B,t,h,sorted(found,key=lambda f:f[1])[:3]))
print('TMAX',TMAX,'CAPF',CAPF,'S inputs',nB,'with >=1 entrance (o>=h+6, C in S, C<B)',nEnt,'total entrances',tot)
print('by h: (inputs, with entrance)',sorted(byh.items()))
for f in first: print(f)
