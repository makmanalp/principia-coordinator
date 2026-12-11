"""Residue-class descent search in z = x+1 coordinates.
T: z even -> 3z/2 (E), z odd -> (z+1)/2 (O).  T_same(G): z ~ 4z whenever 2^G | z (J).
A class is z = A t + B (t >= 0).  A word of letters E,O,J and inverses valid on the whole class
that ends in A' t + B' with A' < A is a uniform descent rule.  Exact integers only."""
import sys, heapq
from fractions import Fraction
def moves(A,B,G,useJ):
    out=[]
    if A%2==0:
        if B%2==0: out.append(('E',3*A//2,3*B//2))
        else: out.append(('O',A//2,(B+1)//2))
    out.append(('o',2*A,2*B-1))
    if A%3==0 and B%3==0: out.append(('e',2*A//3,2*B//3))
    if useJ:
        q=1<<G
        if A%q==0 and B%q==0: out.append(('J',4*A,4*B))
        q=1<<(G+2)
        if A%q==0 and B%q==0: out.append(('j',A//4,B//4))
    return out
def descend(A,B,G,useJ,cap,K):
    seen={(A,B):None}; h=[(A,0,A,B)]; n=0; lim=A<<K
    while h and n<cap:
        a,_,a2,b2=heapq.heappop(h); n+=1
        for l,a3,b3 in moves(a2,b2,G,useJ):
            if a3>lim or (a3,b3) in seen or a3+b3<2: continue
            seen[(a3,b3)]=(l,a2,b2)
            if a3<A:
                w=[];s=(a3,b3)
                while seen[s]: w.append(seen[s][0]); s=seen[s][1:]
                return ''.join(reversed(w)),(a3,b3)
            heapq.heappush(h,(a3,n,a3,b3))
    return None
def run(G,useJ,levels,cap,K,show=6):
    todo=[(1,0)]; meas=Fraction(1)
    for lv in range(levels):
        p=3 if lv%3==2 else 2
        nxt=[]
        for A,B in todo:
            for i in range(p):
                A2,B2=A*p,B+i*A
                if descend(A2,B2,G,useJ,cap,K) is None: nxt.append((A2,B2))
        todo=nxt
        M=todo[0][0] if todo else 0
        frac=Fraction(len(todo),M) if M else 0
        print(f"G={G} J={useJ} level {lv+1} mod {M}: unresolved classes {len(todo)} density {float(frac):.5f}",flush=True)
        if not todo: break
    for A,B in todo[:show]: print("   stuck z =",B,"mod",A,"  (x =",B-1,")")
    return todo
if __name__=="__main__":
    G=int(sys.argv[1]); useJ=sys.argv[2]=='1'; levels=int(sys.argv[3]); cap=int(sys.argv[4])
    run(G,useJ,levels,cap,10)
