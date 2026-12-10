import sys
from fractions import Fraction as F
sys.path.insert(0,'.'); sys.path.insert(0,sys.argv[1])
from points import cell
from fork import moves
from collections import deque
n,m=map(int,sys.argv[2:4]); u2=F(-13,9)
for a in sys.argv[4:]:
    u3=F(a); u0,M=cell(u2,u3,n,m)
    for e in (7,10,14,17):
        seen={(u0,M):""}; dq=deque([(u0,M)])
        while dq:
            x0,s=dq.popleft()
            for y0,t,l in moves(x0,s,u0,M):
                if t>(M<<e) or (y0,t) in seen: continue
                seen[(y0,t)]=seen[(x0,s)]+l; dq.append((y0,t))
        lo2=sorted((F(s,M),w) for (x,s),w in seen.items() if s<=2*M)
        lo18=sum(1 for (x,s) in seen if s<=18*M)
        print(f"u3={u3} e={e} reach={len(seen)} slope<=2: {len(lo2)} slope<=18: {lo18}")
    print("   slope<=2 nodes:",[(str(a),w) for a,w in lo2])
