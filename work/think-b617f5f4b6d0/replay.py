"""Independent replay of cert_G<G>.txt: disjoint cover of all residues, every step a legal edge
(T step, or z ~ 4z with 2^G | z), strict descent for every z in 3..N.  Exact integers."""
import sys
from fractions import Fraction
G=int(sys.argv[1]); N=int(sys.argv[2])
rules=[(int(a),int(b),w) for a,b,w in (l.split() for l in open(sys.argv[3]))]
assert sum(Fraction(1,A) for A,B,w in rules)==1
L=max(A for A,B,w in rules)
assert all(L%A==0 for A,B,w in rules)
def step(z,l):
    if l=='E': assert z%2==0; return 3*z//2
    if l=='O': assert z%2==1; return (z+1)//2
    if l=='o': return 2*z-1
    if l=='e': assert z%3==0; return 2*z//3
    if l=='J': assert z%(1<<G)==0; return 4*z
    if l=='j': assert z%(1<<(G+2))==0; return z//4
# symbolic check on each class z = A t + B: parities decided by the class, final slope < A
for A,B,w in rules:
    a,b=A,B
    for l in w:
        if l=='E': assert a%2==0 and b%2==0; a,b=3*a//2,3*b//2
        elif l=='O': assert a%2==0 and b%2==1; a,b=a//2,(b+1)//2
        elif l=='o': a,b=2*a,2*b-1
        elif l=='e': assert a%3==0 and b%3==0; a,b=2*a//3,2*b//3
        elif l=='J': q=1<<G; assert a%q==0 and b%q==0; a,b=4*a,4*b
        elif l=='j': q=1<<(G+2); assert a%q==0 and b%q==0; a,b=a//4,b//4
    assert a<A
idx={}
for A,B,w in rules: idx.setdefault(A,{})[B%A]=w
exc=[]
for z in range(2,N+1):
    hit=[idx[A][z%A] for A in idx if z%A in idx[A]]
    assert len(hit)==1
    y=z; ok=True
    for l in hit[0]:
        y=step(y,l); ok&=(y>=2)
    if not ok or y>=z: exc.append(z)
print(f"G={G}: {len(rules)} rules, lcm modulus {L}, longest word {max(len(w) for A,B,w in rules)}; symbolic check passed; integer replay z=2..{N} passed; exceptions {exc}")
