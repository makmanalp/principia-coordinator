# own code: turn hit.c histograms into N_y(X,c) tables and local exponents. usage: python3 -I tab.py file... 
import sys, math
from collections import defaultdict
H=defaultdict(int)
for f in sys.argv[1:]:
    for line in open(f):
        y,b,j,c=map(int,line.split()); H[(y,b,j)]+=c
ys=sorted({k[0] for k in H}); bs=sorted({k[1] for k in H}); KM=max(bs)
G=math.log(4/3); cs=[2,3,4,5,6,2/G,8,9]
def N(y,k,c):
    J=c*k*math.log(2)
    return sum(v for (yy,b,j),v in H.items() if yy==y and b<=k and j<=J)
def I(p): return math.log(2)+p*math.log(p)+(1-p)*math.log(1-p)
print("heuristic exponent 1-c*I(p_c):", ["%.3f"%(1-c*I((math.log(2)-1/c)/math.log(3))) if c<2/G else "1" for c in cs])
for y in ys:
    print("target",y)
    ks=list(range(14,KM+1,2)) if KM%2==0 else list(range(15,KM+1,2))
    for c in cs:
        vals=[N(y,k,c) for k in ks]
        ex=["%.3f"%(math.log2(vals[i]/vals[i-1])/2) if vals[i-1]>0 and vals[i]>0 else "-" for i in range(1,len(vals))]
        print("  c=%.3f"%c, "N(2^%d)=%d"%(ks[-1],vals[-1]), "ratio to X/3: %.4f"%(vals[-1]/(2**ks[-1]/3)), "local exps", " ".join(ex))
