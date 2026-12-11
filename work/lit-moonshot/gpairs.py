# joint phases of consecutive one-step links G(v), G(2v), G(4v), G(8v), all v <= N (no restriction)
import sys
exec(open(sys.argv[0].replace('gpairs','gsplit')).read().split("N=60000")[0])
def p(v): return (tau(8*v-1)-tau(4*v-1)-1)%2
from collections import Counter
N=200000
c=Counter()
for v in range(1,N+1):
    c[tuple(p(v<<j) for j in range(4))]+=1
for k,n in sorted(c.items()): print(k,n)
