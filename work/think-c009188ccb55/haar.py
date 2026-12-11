# exact Haar mass of hitting (0,0) by depth n, from (3,13): dp over states with integer weights 2^-n
import sys; sys.path.insert(0,'<repo>/work/think-c009188ccb55')
import sys
from chain import child
N=int(sys.argv[1])
cur={(3,13):1}; hit=0  # weights: counts at depth n (denominator 2^n)
for n in range(1,N+1):
    nxt={}; hit*=2
    for (d,z),c in cur.items():
        for e in (0,1):
            s=child(d,z,e)
            if s==(0,0): hit+=c
            else: nxt[s]=nxt.get(s,0)+c
    cur=nxt
    if n%2==0 or n==N:
        md=max(d for d,_ in cur); 
        print(n,'hit',hit,'/2^%d'%n,'= %.6f'%(hit/2**n),'states',len(cur),'max d',md,'(1-mu)*sqrt(n)=%.3f'%((1-hit/2**n)*n**0.5),flush=True)
