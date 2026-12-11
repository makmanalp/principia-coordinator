# E3 control: the same strings read in T_q, q=1091 (left constant c=1). Meet_q <=> same terminal cycle.
import sys, random; sys.path.insert(0,'.')
from srs import val
q=1091
def Tq(n): return n//2 if n%2==0 else (3*n+q)//2
cache={}
def cyc(n):
    path=[]; seen={}
    x=n
    while x not in seen and x not in cache:
        seen[x]=len(path); path.append(x); x=Tq(x)
    if x in cache: c=cache[x]
    else: c=min(path[seen[x]:])
    for p in path[:2000]: cache[p]=c
    return c
L=(('L',1),)
same=0; tot=0; cycles={}
for r in range(1,400):
    a=val(L+('f',)+('2',)*(r+3)+('R',),q); b=val(L+('f',)+('2',)*r+('R',),q)
    ca,cb=cyc(a),cyc(b); tot+=1; same+=(ca==cb); cycles[ca]=cycles.get(ca,0)+1
print("Mersenne-family strings L f 2^(r+3) R vs L f 2^r R in T_1091, r<400: joinable %d of %d; cycle minima seen: %s"%(same,tot,sorted(cycles.items())))
rnd=random.Random(5); same=0; tot=0; cy={}
for _ in range(4000):
    u=tuple(rnd.choice('ft') for _ in range(40))
    a=val(L+u+tuple('ffft01')+('R',),q); b=val(L+u+tuple('ffft00tt')+('R',),q)
    assert b==4*a-q
    ca,cb=cyc(a),cyc(b); tot+=1; same+=(ca==cb); cy[ca]=cy.get(ca,0)+1
print("main-ray strings L u ffft01 R vs L u ffft00tt R (random 40-digit u) in T_1091: joinable %d of %d; cycles: %s"%(same,tot,sorted(cy.items())))
# q=1 sanity: Meet(3^(r+4)-1, 3^(r+1)-1) merge location
def T(n): return n//2 if n%2==0 else (3*n+1)//2
