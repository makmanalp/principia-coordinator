# Adaptive descent covering for the grammar o,h,r,d (ordinary Collatz moves, both directions)
# plus the scaling letter t: x -> x/3 (3|x) and T: x -> 3x.
# Family n = a + 2^p 3^q j (j>=0). A class is "covered" if a guarded word reaches a family of smaller slope.
# mode 'all': t allowed whenever 3 | a (q>=1).  mode 'unit': t only when v3(x)=1 exactly (needs q>=2, a%9!=0)
#   and T only when x coprime to 3 (q>=1, a%3!=0)  [scaling P(3w)<->P(w) only for 3-units w]
# mode 'none': no scaling letter (pure Collatz control).
import sys, math
from collections import deque
L3=math.log2(3)
def nbrs(a,p,q,mode):
    out=[]
    if p>=1:
        if a&1: out.append((3*a+1,p,q+1,'o'))
        else: out.append((a>>1,p-1,q,'h'))
        if q>=1 and a%3==1 and not (a&1): out.append(((a-1)//3,p,q-1,'r'))
    out.append((2*a,p+1,q,'d'))
    if mode=='all':
        if q>=1 and a%3==0: out.append((a//3,p,q-1,'t'))
        out.append((3*a,p,q+1,'T'))
    elif mode=='unit':
        if q>=2 and a%3==0 and a%9!=0: out.append((a//3,p,q-1,'t'))
        if q>=1 and a%3!=0: out.append((3*a,p,q+1,'T'))
    return out
def descent(a,p,q,mode,B,cap):
    s0=p+q*L3; S=(a,p,q); par={S:None}; dq=deque([S])
    while dq:
        x=dq.popleft()
        for (a2,p2,q2,L) in nbrs(x[0],x[1],x[2],mode):
            s=p2+q2*L3
            if s>s0+B: continue
            y=(a2,p2,q2)
            if y in par: continue
            par[y]=(x,L)
            if s<s0-1e-9:
                w=[]; z=y
                while par[z] is not None: z,l=par[z]; w.append(l)
                return ''.join(reversed(w))
            if len(par)>=cap: return None
            dq.append(y)
    return None
if __name__=="__main__":
    mode=sys.argv[1]; B=float(sys.argv[2]); cap=int(sys.argv[3]); depth=int(sys.argv[4])
    # start classes mod 6: a in 1..6
    level=[(a,1,1) for a in range(1,7)]
    maxlen=0; longest=None
    for d in range(depth+1):
        rest=[]
        for (a,p,q) in level:
            w=descent(a,p,q,mode,B,cap)
            if w is None: rest.append((a,p,q))
            elif len(w)>maxlen: maxlen=len(w); longest=((a,p,q),w)
        dens=sum(1.0/(2**p*3**q) for (a,p,q) in rest)
        print(f"depth {d}: classes {len(level)} uncovered {len(rest)} density {dens:.6g} maxword {maxlen}",flush=True)
        if len(rest)<=12: print("   uncovered:",[(a,2**p*3**q) for a,p,q in rest],flush=True)
        if not rest: print("COVERED. longest word",longest); break
        nxt=[]
        for (a,p,q) in rest:
            S=2**p*3**q
            if p<=q*L3: nxt+= [(a,p+1,q),(a+S,p+1,q)]
            else: nxt+= [(a,p,q+1),(a+S,p,q+1),(a+2*S,p,q+1)]
        level=nxt
        if len(level)>int(sys.argv[5]) : print("too many classes; stop"); break
