# Mirror check for general tree files (CLOSED seed period | wB | w9; OPEN seed period): validity of each leaf by the
# Python mirror of HeightTwoChainKernel.valid, concrete replay, and exact partition of the given root class.
import sys, random
from fractions import Fraction
sys.path.insert(0,'<repo>/work/think-6e216d6dc7b2')
from mirror import valid, concrete, sites_of, parse
def fac(period):
    t=m=0
    while period%3==0: period//=3; t+=1
    while period%2==0: period//=2; m+=1
    assert period==1
    return t,m
def load(files):
    leaves=[]; opens=[]
    for f in files:
        for l in open(f):
            p=l.split('|'); h=p[0].split()
            if h and h[0]=='OPEN': opens.append((int(h[1]),int(h[2]))); continue
            if not h or h[0]!='CLOSED': continue
            seed,period=int(h[1]),int(h[2]); t,m=fac(period); a=7+m; r=946+1152*seed
            gB=sites_of((a,2+t,r),parse(p[1])); g9=sites_of((a,4+t,9*r-1),parse(p[2]))
            gates=gB+[(fm,j,not bw) for (fm,j,bw) in reversed(g9)]
            leaf=(seed,period,a,gates)
            assert valid(leaf),(seed,period)
            concrete(leaf,list(range(30))+[random.getrandbits(b) for b in (30,100,400) for _ in range(3)])
            leaves.append(leaf)
    return leaves,opens
def lean(leaves):
    return ",\n".join("  ⟨%d, %d, %d, [%s]⟩"%(s,p,a,", ".join("⟨⟨%d, %d⟩, %d, %s⟩"%(fm[0],fm[1],j,'true' if bw else 'false') for (fm,j,bw) in g)) for (s,p,a,g) in leaves)
if __name__=="__main__":
    rs,rp=map(int,sys.argv[1].split(':')); leaves,opens=load(sys.argv[2].split(','))
    cells=[(l[0],l[1]) for l in leaves]+opens
    for s,p in cells: assert p%rp==0 and s%rp==rs
    tot=sum(Fraction(rp,p) for s,p in cells); assert tot==1,tot
    # disjointness: sort by period, check pairwise within buckets via residues
    seen={}
    for s,p in sorted(cells,key=lambda x:x[1]):
        for (p2,S) in seen.items():
            assert s%p2 not in S,(s,p)
        seen.setdefault(p,set()).add(s)
    op=sum(Fraction(rp,p) for s,p in opens)
    print(f"root {rs} mod {rp}: {len(leaves)} leaves valid (mirror of HeightTwoChainKernel.valid + concrete replay), gates {sum(len(l[3]) for l in leaves)}, max {max(len(l[3]) for l in leaves)} per leaf; exact partition; open cells {len(opens)} share {op} = {float(op):.6f}; max period {max(p for _,p in cells)}")
    if len(sys.argv)>3: open(sys.argv[3],'w').write("def book : List Leaf := [\n"+lean(leaves)+"\n]\n")
