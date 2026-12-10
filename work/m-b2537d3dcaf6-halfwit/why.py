import sys
from fractions import Fraction as F
from math import gcd
sys.path.insert(0,'.'); sys.path.insert(0,sys.argv[1])
from points import cell
from fork import moves
from cells import BANNED, status
from collections import deque, Counter
def hit(c0,cs):
    for m,r in BANNED:
        if cs%m==0 and c0%m==r: return (m,r)
    return None
n,m,e=map(int,sys.argv[2:5]); u2=F(-13,9)
for a in sys.argv[5:]:
    u3=F(a); u0,M=cell(u2,u3,n,m)
    seen={(u0,M)}; dq=deque([(u0,M)]); cnt=Counter(); und=0; slopes=Counter()
    while dq:
        x0,s=dq.popleft()
        sl=F(s,M)
        if sl<1: slopes[str(sl)]+=1
        if s%9==0 and x0%9==1:
            st=status(x0,s)
            if sl>2 or (sl==2 and x0>=2*u0): cnt[('G','too big' if sl>2 else 'slope 2, c>=2u')]+=1
            elif st=='free': cnt[('G','ADMITTED',str(sl))]+=1
            elif st is None: und+=1
            else: cnt[('G','charged',str(sl),hit(x0,s))]+=1
        if s%81==0 and x0%81==8:
            c0=(x0+1)//9; cs=s//9; st=status(c0,cs); sc=F(cs,M)
            if sc>2 or (sc==2 and c0>=2*u0): cnt[('R','too big')]+=1
            elif st=='free': cnt[('R','ADMITTED',str(sc))]+=1
            elif st is None: und+=1
            else: cnt[('R','charged',str(sc),hit(c0,cs))]+=1
        for y0,t,l in moves(x0,s,u0,M):
            if t>(M<<e) or (y0,t) in seen: continue
            seen.add((y0,t)); dq.append((y0,t))
    print(f"u3={u3} excursion 2^{e}: reach={len(seen)} undetermined={und} nodes with slope<1: {dict(slopes)}")
    for k,v in sorted(cnt.items(),key=str): print("   ",k,v)
