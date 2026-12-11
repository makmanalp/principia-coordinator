import sys
from collections import Counter
sys.argv=['x','14','5','80']
exec(open('cert.py').read().split("cnt=Counter()")[0])
c=Counter()
for r in range(7,M,8): c[classify(r)[0]=='D']+=1
print('n=7 mod 8 at 2^14 3^5: D',c[True],'non-D',c[False])
