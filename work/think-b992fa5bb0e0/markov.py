# hitting probability of the merged state (0,0) for the delta-automaton driven by fair parity bits
import sys
sys.path.insert(0,'.')
from delta import step, Fr, T
from fractions import Fraction
def run(k0,d0,prefix,D):
    k,d=k0,Fr(d0)
    for p in prefix: k,d=step(k,d,p)
    dist={(k,d):Fraction(1)}
    out=[]
    for t in range(1,D+1):
        nd={}
        for (k,d),w in dist.items():
            if (k,d)==(0,0): nd[(0,Fr(0))]=nd.get((0,Fr(0)),0)+w; continue
            for p in (0,1):
                s=step(k,d,p); nd[s]=nd.get(s,0)+w/2
        dist=nd
        out.append((t,float(dist.get((0,Fr(0)),0)),len(dist))); print(t+len(prefix),round(out[-1][1],5),len(dist),flush=True)
    return out
if __name__=="__main__":
    # height 6 of row 224: y=9n-1, n=T^4(B); y mod 32 = 19 -> word 1,1,0,0,1 ; y' = 3y-4 : state (1,-4)
    run(1,-4,[1,1,0,0,1],int(sys.argv[1]))
