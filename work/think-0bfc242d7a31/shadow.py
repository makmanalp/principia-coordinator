# restricted run: only residues r = -5 mod 2^R, modulus M=2^A 3^B. Reports unresolved residues and their 2-adic distance to -5.
import sys
from collections import Counter
A,B,DEPTH,R=map(int,sys.argv[1:5])
sys.argv=['x',str(A),str(B),str(DEPTH)]
exec(open('cert.py').read().split("cnt=Counter()")[0])
cnt=Counter(); val=Counter()
for r in range((-5)%2**R,M,2**R):
    c,w,par=classify(r); cnt[c]+=1
    if c=='U':
        x=r+5; v=0
        while x%2==0 and v<A: x//=2; v+=1
        val[v]+=1
print('A=%d B=%d R=%d classes %d'%(A,B,R,sum(cnt.values())),dict(cnt),'U by v2(n+5):',sorted(val.items()))
