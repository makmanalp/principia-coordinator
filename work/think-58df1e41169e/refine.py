import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
import sys,time
from g import *
n0=int(sys.argv[1]); n1=int(sys.argv[2]); cap=int(sys.argv[3])
cells=[int(x) for x in open(f"open_{n0}_all.txt").read().split()]
t0=time.time()
for n in range(n0+1,n1+1):
    s=144<<n; new=[]
    for j in cells:
        for jj in (j,j+(1<<(n-1))):
            if leaf(59+144*jj,s,cap,0) is None: new.append(jj)
    cells=new
    print(n,"open",len(cells),"frac %.4f"%(len(cells)/2**n),"t=%.0fs"%(time.time()-t0),flush=True)
    open(f"open_{n}_all.txt","w").write("\n".join(map(str,cells)))
