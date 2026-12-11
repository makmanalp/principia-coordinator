import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from models import *
from math import gcd
q=1091; N=3_000_000
memo,labs=cycles(q,N); print("cycles",labs)
for m in labs:
    w=word(m,q); k,j,c=cword(w); print("min",m,"k",k,"j",j,"2^k-3^j=",2**k-3**j,"c(w)=",c,"check",m*(2**k-3**j)==q*c,"gcd(c,2^k-3^j)=",gcd(c,2**k-3**j),"D=",(2**k-3**j)//gcd(c,2**k-3**j), "x_min=%.3f"%(m/q), "bound 1/(2^(k/j)-3)=%.3f"%(1/(2**(k/j)-3)))
# first literal O / A failures
k=0
while True:
    a,b=2*k+1,3*k+2
    if gcd(a,q)==1 and gcd(b,q)==1 and memo[a]!=memo[b]: print("first literal O failure",a,b,memo[a],memo[b]); break
    k+=1
x=1
while True:
    a,b=x,4*x+1
    if gcd(a,q)==1 and gcd(b,q)==1 and memo[a]!=memo[b]: print("first literal A failure",a,b,memo[a],memo[b]); break
    x+=2
print("51475,77213:",memo[51475],memo[77213]," 19303:",memo[19303])
# homogeneous identities, all q in list
import random
for qq in (1,5,7,13,1091,4001):
    ok=True
    for _ in range(3000):
        g=random.randint(1,20); m=random.randint(1,10**6)
        n=2**g*m-qq
        if n<=0: continue
        y=n
        for _ in range(g): y=T(y,qq)
        ok&=(y==3**g*m-qq)
        x=random.randrange(1,10**6,2)
        ok&=(T(4*x+qq,qq)==4*T(x,qq))
        kk=random.randint(0,10**6)
        ok&=(T(2*kk+qq,qq)==3*kk+2*qq)
    print("q",qq,"T^g(2^g m-q)=3^g m-q, T(4x+q)=4T(x), T(2k+q)=3k+2q:",ok)
# literal versions in q=1091: counterexample counts
print("literal T^g(2^g m-1)=3^g m-1 at q=1091, g=1,m=1:",T(1,q),"vs",2)
# lever: smallest n in U not in component of 1
print("smallest n coprime not in comp of 1:",min(n for n in range(1,N) if gcd(n,q)==1 and memo[n]!=memo[1]), " x=n/q")
