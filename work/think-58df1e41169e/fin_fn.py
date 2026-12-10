import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from collections import deque
from g import *
def bfs(a,s,ms,cap):
    Ab,Sb=2*a,2*s; x0=(a,s); seen={x0:""}; q=deque([x0])
    while q and len(seen)<cap:
        x=q.popleft()
        if fin(x,Ab,Sb): return seen[x],len(seen),True
        for op in range(6):
            y=step(x,op,Ab,Sb)
            if y is None or y in seen or y[1]>ms*s: continue
            seen[y]=seen[x]+L[op]; q.append(y)
    return None,len(seen),len(seen)<cap
