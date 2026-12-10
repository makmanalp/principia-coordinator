import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from fractions import Fraction as Fr
from g import *
from mixed_fn import cell
def acc(a,s,w):
    Ab,Sb=2*a,2*s; x=(a,s)
    for c in w:
        x=step(x,L.index(c),Ab,Sb)
        if x is None: return False
    return fin(x,Ab,Sb)
W="ODDDDDDIIIDIIDIIDIIIRHHHOHHI"
best=None
for n in range(0,30):
    for m in range(0,20):
        a,s=cell(Fr(-13,9),-103,n,m)
        if acc(a,s,W) and (best is None or s<best[1]): best=(a,s,n,m)
print("W accepted on smallest cell a,s,n,m =",best)
a,s,n,m=best
print("check a mod 144:",a%144,"h:",h_of(a), "u2 residue ok")
for (aa,ss,w) in [(59,864*27,"ORHOHH"),(59+864,864*27,"ORHOHH"),(59+864*2,864*27,"ORHOHH")]:
    print(aa,ss,w,acc(aa,ss,w))
# which c-classes mod 27 for u=59 mod 864
for t in range(3): print("u=",59+864*t,"c=",(59+864*t+1)//6,"c mod 27=",((59+864*t+1)//6)%27)
