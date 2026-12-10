# Literal-integer check of the 8-rule descent: Collatz moves + scaling 3w ~ w ONLY at odd w coprime to 3.
def step(n,L):
    if L=='o': return 3*n+1 if n&1 else None          # odd step
    if L=='h': return n>>1 if n%2==0 else None         # halving
    if L=='d': return 2*n                              # inverse halving
    if L=='r': return (n-1)//3 if (n%3==1 and ((n-1)//3)&1) else None   # inverse odd step
    if L=='t': return n//3 if (n%3==0 and (n//3)%3!=0 and (n//3)%2==1) else None  # 3w -> w
    if L=='T': return 3*n if (n%3!=0 and n%2==1) else None                         # w -> 3w
def rule(n):
    if n%2==0: return 'even','h',lambda n:n//2
    if n%4==1: return 'a','ohh',lambda n:(3*n+1)//4
    if n%3==2: return 'b','dr',lambda n:(2*n-1)//3
    if n%8==7 and n%3: return 'c','Tohhr',lambda n:(3*n-1)//4
    if n%3==0 and n%9: return 'd','t',lambda n:n//3
    if n%9==0: return 'e','ohoddrtohohoddrtdrtohhh',lambda n:(n+1)//2
    if n%16==3: return 'f','ohohhh',lambda n:(9*n+5)//16
    if n%9==4: return 'g1','ddrdr',lambda n:(8*n-5)//9
    return 'g2','ohohhoddrdrdrt',lambda n:(2*n+1)//3
from collections import Counter
C=Counter(); bad=0
for n in range(2,2_000_001):
    name,w,f=rule(n); m=n
    for L in w:
        m=step(m,L)
        if m is None: break
    if m is None or m!=f(n) or not (0<m<n): bad+=1; print("FAIL",n,name,m); 
    C[name]+=1
    if bad>5: break
print("n=2..2e6 failures:",bad); print(dict(C))
