import sys, random
sys.path.insert(0,sys.argv[1])
from cells import search
n=int(sys.argv[2]); ns=int(sys.argv[3]); cap=int(sys.argv[4]); res=int(sys.argv[5]); mod=int(sys.argv[6])
random.seed(3); M=144<<n; op=[]; cl=[]
for _ in range(ns):
    k=random.randrange(1<<n); k=k-(k%mod)+res
    u0=59+144*k; w=search(u0,M,'G',cap)
    (op if w is None else cl).append((k,w))
print("open",len(op),"of",ns)
for bits in (3,4,5,6,7,8):
    from collections import Counter
    co=Counter(k%(1<<bits) for k,_ in op); ca=Counter(k%(1<<bits) for k,_ in cl)
    print(bits, sorted((r,co[r],ca[r]) for r in set(co)|set(ca)))
for k,_ in op[:12]: print(bin(k)[::-1][:40], k)
import collections
print(collections.Counter(''.join(sorted(set(w)&set('IDGR'))) for _,w in cl).most_common(8))
