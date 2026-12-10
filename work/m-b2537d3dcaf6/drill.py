import sys, random
sys.path.insert(0,sys.argv[1])
from cells import search
# drill.py dir mode cap n0 nroots levels : growth of open descendants below random open depth-n0 cells
mode=sys.argv[2]; cap=int(sys.argv[3]); n0=int(sys.argv[4]); nr=int(sys.argv[5]); L=int(sys.argv[6])
random.seed(11); roots=[]
while len(roots)<nr:
    k=random.randrange(1<<n0)
    if search(59+144*k,144<<n0,mode,cap) is None: roots.append(k)
cur=roots; print(0,len(cur),flush=True)
for l in range(1,L+1):
    n=n0+l; nxt=[]
    for k in cur:
        for kk in (k,k+(1<<(n-1))):
            if search(59+144*kk,144<<n,mode,cap) is None: nxt.append(kk)
    print(l,len(nxt),"factor %.3f"%(len(nxt)/max(len(cur),1)),flush=True); cur=nxt
