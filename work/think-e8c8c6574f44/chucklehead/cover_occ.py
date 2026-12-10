# Same covering test, but the scaling letter is only the OCCURRING one from n-14458a215e:
# P(3^k w) <-> P(w) for odd w with 2^H w = 17 mod 243, k = 1 (H=4,6,7), (H-5)/2 (odd H>=9), H/2-1 (even H>=8).
import sys, math
from collections import deque
L3=math.log2(3)
KMAX=int(sys.argv[5]) if len(sys.argv)>5 else 4
occ={}   # residue of w mod 243 -> list of k
for H in range(4,60):
    if H==5: continue
    k = 1 if H in (4,6,7) else ((H-5)//2 if H%2 else H//2-1)
    if k<=KMAX: occ.setdefault((17*pow(2,-H,243))%243,[]).append(k)
def nbrs(a,p,q):
    out=[]
    if p>=1:
        if a&1: out.append((3*a+1,p,q+1))
        else: out.append((a>>1,p-1,q))
        if q>=1 and a%3==1 and not (a&1): out.append(((a-1)//3,p,q-1))
        if a&1:
            if q>=5 and a%3:
                for k in occ.get(a%243,()): out.append((a*3**k,p,q+k))
            for k in range(1,KMAX+1):
                if q>=k+5 and a%3**k==0:
                    w=a//3**k
                    if w%3 and k in occ.get(w%243,()): out.append((w,p,q-k))
    out.append((2*a,p+1,q))
    return out
def descent(a,p,q,B,cap):
    s0=p+q*L3; S=(a,p,q); seen={S}; dq=deque([S])
    while dq:
        x=dq.popleft()
        for y in nbrs(*x):
            s=y[1]+y[2]*L3
            if s>s0+B or y in seen: continue
            seen.add(y)
            if s<s0-1e-9: return True
            if len(seen)>=cap: return False
            dq.append(y)
    return False
B=float(sys.argv[1]); cap=int(sys.argv[2]); depth=int(sys.argv[3]); maxc=int(sys.argv[4])
print("occurring classes mod 243:",occ,flush=True)
level=[(a,1,1) for a in range(1,7)]
for d in range(depth+1):
    rest=[c for c in level if not descent(*c,B,cap)]
    dens=sum(1.0/(2**p*3**q) for (a,p,q) in rest)
    print(f"depth {d}: mod 2^{level[0][1]} 3^{level[0][2]} classes {len(level)} uncovered {len(rest)} density {dens:.6g}",flush=True)
    if not rest: print("COVERED"); break
    level=[]
    for (a,p,q) in rest:
        S=2**p*3**q
        if p<=q*L3: level+= [(a,p+1,q),(a+S,p+1,q)]
        else: level+= [(a,p,q+1),(a+S,p,q+1),(a+2*S,p,q+1)]
    if len(level)>maxc: print("too many classes; stop"); break
