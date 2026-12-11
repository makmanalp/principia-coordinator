"""Build and independently replay a descent certificate for T_same(G) => one class.
Usage: cert.py G levels cap N.  Writes cert_G<G>.txt (class modulus, residue, word)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import descend
G=int(sys.argv[1]); levels=int(sys.argv[2]); cap=int(sys.argv[3]); N=int(sys.argv[4])
rules=[]; todo=[(1,0)]
for lv in range(levels):
    p=3 if lv%3==2 else 2; nxt=[]
    for A,B in todo:
        for i in range(p):
            A2,B2=A*p,B+i*A
            r=descend(A2,B2,G,True,cap,10)
            if r is None: nxt.append((A2,B2))
            else: rules.append((A2,B2,r[0]))
    todo=nxt
    if not todo: break
assert not todo, todo
open(f"cert_G{G}.txt","w").write(''.join(f"{A} {B} {w}\n" for A,B,w in rules))
# coverage: densities sum to 1 and classes disjoint (tree construction); check numerically too
from fractions import Fraction
assert sum(Fraction(1,A) for A,B,w in rules)==1
# independent integer replay (does not use descent.moves)
def step(z,l):
    if l=='E': assert z%2==0; return 3*z//2
    if l=='O': assert z%2==1; return (z+1)//2
    if l=='o': return 2*z-1
    if l=='e': assert z%3==0; return 2*z//3
    if l=='J': assert z%(1<<G)==0; return 4*z
    if l=='j': assert z%(1<<(G+2))==0; return z//4
exc=[]
for z in range(2,N+1):
    hit=[(A,B,w) for A,B,w in rules if z%A==B%A]
    assert len(hit)==1
    y=z; ok=True
    for l in hit[0][2]:
        y=step(y,l)
        if y<2: ok=False
    if not ok or y>=z: exc.append(z)
print(f"G={G}: {len(rules)} rules, max modulus {max(A for A,B,w in rules)}, max word length {max(len(w) for A,B,w in rules)}")
print(f"replayed z=2..{N}: every step a legal edge; exceptions (no strict descent or a node <2): {exc}")
# exceptions must reach z=2 (x=1) by T alone
for z in exc:
    y=z;n=0
    while y!=2 and n<10000: y=3*y//2 if y%2==0 else (y+1)//2; n+=1
    assert y==2
print("exceptions all reach z=2 (x=1) under T")
