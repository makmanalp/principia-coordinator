import sys
sys.path.insert(0,'.')
from delta import *
import collections
M=14
tab=collections.defaultdict(list)
def build(m,k,d,bits):
    tab[(k,d)].append(bits)
    if m==M: return
    build(m+1,*step(k,d,0),bits+'0'); build(m+1,*step(k,d,1),bits+'1')
build(0,2,-1,'')
print(len(tab))
for s,ws in sorted(tab.items(),key=lambda t:-len(t[1]))[:12]: print(s,len(ws),ws[:8])
