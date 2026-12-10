import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from fractions import Fraction as Fr
from g import *
from germ import kstar
u2=Fr(int(sys.argv[1]),int(sys.argv[2])); n=int(sys.argv[3]); mmax=int(sys.argv[4]); fd=int(sys.argv[5]); cap=int(sys.argv[6])
k=kstar(u2,n); base=144<<n
cells=[0]; meas=Fr(0)
for m in range(0,mmax+1):
    new=[]; ex=None; kinds={}
    for i in cells:
        r=leaf(59+144*(k+(i<<n)),base*3**m,cap,fd)
        if r is None: new.append(i)
        else:
            meas+=Fr(1,3**m)
            key=r[0]+("+gate" if any(c in "".join(r[1:]) for c in "GR") else "")
            kinds[key]=kinds.get(key,0)+1
            if ex is None or len("".join(r[1:]))<len("".join(ex[1][1:])): ex=(i,r)
    print(f"m={m}: tested {len(cells)} closed {len(cells)-len(new)} kinds {kinds} closed measure so far {float(meas):.4f}",flush=True)
    if ex: print("   shortest e.g. i=%d (u = %d mod %d): %s"%(ex[0],(59+144*(k+(ex[0]<<n)))%(9*3**m*16), 9*3**m*16, ex[1]))
    if m<mmax: cells=[i+j*3**m for i in new for j in range(3)]
    else: print("   open residues i mod 3^%d:"%m, new[:40], "count",len(new))
