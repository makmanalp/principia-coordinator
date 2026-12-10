import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from fin_fn import bfs
cells=[0]
for m in range(0,9):
    s=144*3**m; new=[]
    for i in cells:
        w,nn,ex=bfs(59+144*i,s,256,4000)
        if w is None: new.append(i)
    print("ternary-only m=%d: tested %d open %d, open measure %.4f"%(m,len(cells),len(new),len(new)/3**m),flush=True)
    cells=[i+j*3**m for i in new for j in range(3)]
